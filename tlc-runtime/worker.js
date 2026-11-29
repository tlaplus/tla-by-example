// One Web Image instance per Worker: TLC holds state in Java statics.
self.onmessage = async ({ data: { spec, config, extraModules } }) => {
  self.onmessage = null;
  try {
    importScripts("./tlc.js");
    const vmConfig = new globalThis.GraalVM.Config();
    vmConfig.wasm_path = new URL("./tlc.js.wasm", self.location.href).href;
    const args = [spec, config, ...extraModules.flatMap(({ name, content }) => [name, content])];
    const { exitCode } = await globalThis.GraalVM.run(args, vmConfig);
    self.postMessage({ type: "result", exitCode });
  } catch (error) {
    self.postMessage({ type: "error", message: error instanceof Error ? error.message : String(error) });
  }
};
