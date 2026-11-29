import { execFile } from "node:child_process";
import { mkdtemp, rm, writeFile } from "node:fs/promises";
import { tmpdir } from "node:os";
import { join, resolve } from "node:path";

type Module = { name: string; content: string };
const jar = resolve(".tlc/bundle/tla2tools.jar");

export async function runJvmTlc(spec: string, config: string, modules: Module[] = []) {
  const dir = await mkdtemp(join(tmpdir(), "tla-lesson-"));
  try {
    const name = spec.match(/^-{4,}\s+MODULE\s+(\w+)\s+-{4,}/m)?.[1];
    if (!name) throw new Error("Missing test model name.");
    await Promise.all([
      writeFile(join(dir, `${name}.tla`), spec),
      writeFile(join(dir, `${name}.cfg`), config),
      ...modules.map((module) => writeFile(join(dir, module.name), module.content)),
    ]);
    return await new Promise<{ exitCode: number; output: string }>((resolve, reject) => {
      execFile("java", [
        "-XX:+UseParallelGC", "-jar", jar, "-workers", "1",
        "-noGenerateSpecTE", "-metadir", join(dir, "states"), name,
      ], { cwd: dir, timeout: 90_000 }, (error, stdout, stderr) => {
        if (error && typeof error.code !== "number") reject(error);
        else resolve({ exitCode: Number(error?.code ?? 0), output: stdout + stderr });
      });
    });
  } finally {
    await rm(dir, { recursive: true, force: true });
  }
}

export function classifyTlcOutput(output: string) {
  return {
    violated: /\b(?:is|was|were) violated\b|Deadlock reached/.test(output),
    completed: /Model checking completed/.test(output),
    distinct: [...output.matchAll(/\b([\d,]+) distinct states found/g)].at(-1)?.[1],
  };
}
