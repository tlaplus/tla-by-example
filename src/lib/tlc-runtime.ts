export interface ExtraModule {
  name: string;
  content: string;
}

interface TlcRequest {
  spec: string;
  config: string;
  extraModules: ExtraModule[];
}

interface TlcRunOptions {
  signal: AbortSignal;
  onOutput: (text: string) => void;
}

async function loadWorkerUrl(signal: AbortSignal) {
  const root = `${process.env.NEXT_PUBLIC_BASE_PATH || ""}/tlc`;
  const response = await fetch(`${root}/manifest.json`, { signal, cache: "no-cache" });
  if (!response.ok) throw new Error(`TLC runtime manifest could not be loaded (HTTP ${response.status}).`);
  const manifest: { id?: unknown } = await response.json();
  if (typeof manifest?.id !== "string" || !/^[a-f0-9]{64}$/.test(manifest.id)) {
    throw new Error("Invalid TLC runtime manifest.");
  }
  return `${root}/${manifest.id}/worker.js`;
}

function runWorker(
  url: string,
  request: TlcRequest,
  { signal, onOutput, onStarted }: TlcRunOptions & { onStarted: () => void },
) {
  return new Promise<number>((resolve, reject) => {
    signal.throwIfAborted();
    const worker = new Worker(url);

    function dispose() {
      signal.removeEventListener("abort", abort);
      worker.onmessage = null;
      worker.onerror = null;
      worker.onmessageerror = null;
      worker.terminate();
    }

    function fail(error: unknown) {
      dispose();
      reject(error);
    }

    function abort() {
      fail(signal.reason);
    }

    signal.addEventListener("abort", abort, { once: true });
    worker.onmessage = ({ data }) => {
      if (data?.type === "started") {
        onStarted();
      } else if (data?.type === "output" && typeof data.text === "string") {
        onOutput(data.text);
      } else if (data?.type === "result" && Number.isInteger(data.exitCode)) {
        dispose();
        resolve(data.exitCode);
      } else if (data?.type === "error" && typeof data.message === "string") {
        fail(new Error(data.message));
      } else {
        fail(new Error("Invalid response from the TLC worker."));
      }
    };
    worker.onerror = () => fail(new Error("The TLC worker could not load or stopped unexpectedly."));
    worker.onmessageerror = () => fail(new Error("Could not read the TLC worker response."));
    try {
      worker.postMessage(request);
    } catch (error) {
      fail(error);
    }
  });
}

export async function runTlc(
  request: TlcRequest,
  { signal, onOutput }: TlcRunOptions,
): Promise<number> {
  if (typeof Worker === "undefined" || typeof WebAssembly === "undefined") {
    throw new Error("This browser does not support Web Workers and WebAssembly. Use a current browser or Run in VS Code.");
  }
  const startup = new AbortController();
  const timer = setTimeout(() => startup.abort(new Error("TLC took too long to download or start.")), 5 * 60_000);
  const onAbort = () => startup.abort(signal.reason);
  signal.addEventListener("abort", onAbort, { once: true });

  try {
    signal.throwIfAborted();
    const url = await loadWorkerUrl(startup.signal);
    return await runWorker(url, request, {
      signal: startup.signal,
      onOutput,
      onStarted: () => clearTimeout(timer),
    });
  } finally {
    clearTimeout(timer);
    signal.removeEventListener("abort", onAbort);
  }
}
