import { execFileSync } from "node:child_process";
import { createHash } from "node:crypto";
import { appendFileSync, cpSync, mkdirSync, mkdtempSync, readFileSync, readdirSync, renameSync, rmSync, statSync, writeFileSync } from "node:fs";
import { fileURLToPath } from "node:url";

process.chdir(fileURLToPath(new URL("../", import.meta.url)));

const upstream = "https://github.com/tlaplus/tlaplus";
const site = process.env.TLC_SITE_URL ?? `https://${readFileSync("CNAME", "utf8").trim()}`;
const releases = `https://github.com/${process.env.TLC_RUNTIME_REPOSITORY ?? "tlaplus/tla-by-example"}/releases/download`;
const hash = (data) => createHash("sha256").update(data).digest("hex");
const checksum = (file) => hash(readFileSync(file));
const digestPattern = /^[a-f0-9]{64}$/;
const revisionPattern = /^[a-f0-9]{40}$/;
const recipeFiles = execFileSync("git", [
  "ls-files", "-z", "--", "tlc-runtime", "scripts/build-tlc-runtime.sh", "scripts/tlc-runtime.mjs",
], { encoding: "utf8" }).split("\0").filter(Boolean);
const normalizedHashes = execFileSync("git", ["hash-object", "--", ...recipeFiles], { encoding: "utf8" });
const recipe = hash(JSON.stringify([recipeFiles, normalizedHashes]));
const runtimeId = (revision, buildRecipe = recipe) => hash(`${revision}:${buildRecipe}`);

function download(url, file) {
  const status = execFileSync("curl", ["-sSL", "--retry", "2", "-w", "%{http_code}", "-o", file, url], { encoding: "utf8" });
  if (status === "404") return false;
  if (status !== "200") throw new Error(`Could not download ${url} (HTTP ${status}).`);
  return true;
}

function readManifest(file) {
  const manifest = JSON.parse(readFileSync(file, "utf8"));
  if (!revisionPattern.test(manifest.revision) || !digestPattern.test(manifest.recipe) ||
      manifest.id !== runtimeId(manifest.revision, manifest.recipe) || !digestPattern.test(manifest.sha256)) {
    throw new Error(`Invalid TLC runtime manifest: ${file}`);
  }
  return manifest;
}

function selectRuntime(selection, workspace) {
  if (selection === "current") {
    const file = `${workspace}/live.json`;
    const url = new URL(`${site.replace(/\/$/, "")}/tlc/manifest.json`);
    if (process.env.GITHUB_RUN_ID) {
      url.searchParams.set("run", `${process.env.GITHUB_RUN_ID}-${process.env.GITHUB_RUN_ATTEMPT}`);
    }
    if (download(url.href, file)) {
      const live = readManifest(file);
      // An explicit rollback remains in effect until this site's recipe changes.
      if (live.siteRecipe === recipe) return { id: live.id, revision: live.recipe === recipe ? live.revision : undefined };
      return { id: runtimeId(live.revision), revision: live.revision };
    }
    selection = readFileSync("tlc-runtime/toolchain.env", "utf8").match(/^TLC_BOOTSTRAP=(\w+)$/m)?.[1];
  } else if (selection.startsWith("id:")) {
    const id = selection.slice(3);
    if (!digestPattern.test(id)) throw new Error("Expected a published TLC runtime ID.");
    return { id };
  } else if (selection === "latest") {
    selection = execFileSync("git", ["ls-remote", "--exit-code", `${upstream}.git`, "HEAD"], { encoding: "utf8" }).split("\t")[0];
  }
  if (!revisionPattern.test(selection)) throw new Error("Expected current, latest, an upstream commit SHA or id:<runtime ID>.");
  return { id: runtimeId(selection), revision: selection };
}

function prepareBundle({ id, revision }, workspace) {
  const archive = `${workspace}/runtime.tar.gz`;
  const release = `${releases}/tlc-${id}`;
  const metadata = `${workspace}/manifest.json`;
  const published = download(`${release}/manifest.json`, metadata);
  if (published) {
    const manifest = readManifest(metadata);
    if (manifest.id !== id || !download(`${release}/runtime.tar.gz`, archive) || checksum(archive) !== manifest.sha256) {
      throw new Error(`Missing or invalid archive for TLC runtime ${id}.`);
    }
    mkdirSync(`${workspace}/bundle`);
    execFileSync("tar", ["-xzf", archive, "-C", `${workspace}/bundle`]);
    return { manifest, published };
  }

  if (!revision) throw new Error(`TLC runtime ${id} has not been published.`);
  execFileSync("bash", ["scripts/build-tlc-runtime.sh", revision, workspace], { stdio: "inherit" });
  execFileSync("tar", ["-czf", archive, "-C", `${workspace}/bundle`, "."]);
  const manifest = { id, revision, recipe, sha256: checksum(archive) };
  writeFileSync(metadata, `${JSON.stringify(manifest, null, 2)}\n`);
  return { manifest, published };
}

function install(workspace, manifest) {
  const { id } = manifest;
  for (const file of ["assets/worker.js", "assets/tlc.js", "assets/tlc.js.wasm", "tla2tools.jar"]) {
    if (!statSync(`${workspace}/bundle/${file}`).size) throw new Error(`Empty TLC runtime file: ${file}`);
  }
  mkdirSync("public/tlc", { recursive: true });
  cpSync(`${workspace}/bundle/assets`, `public/tlc/${id}`, { recursive: true });
  for (const name of readdirSync("public/tlc")) {
    if (digestPattern.test(name) && name !== id) rmSync(`public/tlc/${name}`, { recursive: true });
  }
  rmSync(".tlc/bundle", { recursive: true, force: true });
  for (const file of ["bundle", "manifest.json", "runtime.tar.gz"]) renameSync(`${workspace}/${file}`, `.tlc/${file}`);
  writeFileSync("public/tlc/manifest.json", `${JSON.stringify({ ...manifest, siteRecipe: recipe }, null, 2)}\n`);
}

mkdirSync(".tlc", { recursive: true });
const workspace = mkdtempSync(`${process.cwd()}/.tlc/prepare.`);
try {
  const selected = selectRuntime(process.argv[2] ?? "current", workspace);
  console.log(`Preparing TLC runtime ${selected.id}${selected.revision ? ` from ${selected.revision}` : ""}`);
  const { manifest, published } = prepareBundle(selected, workspace);
  install(workspace, manifest);
  if (process.env.GITHUB_OUTPUT) appendFileSync(process.env.GITHUB_OUTPUT, `id=${manifest.id}\npublished=${published}\n`);
  if (process.env.GITHUB_STEP_SUMMARY) appendFileSync(process.env.GITHUB_STEP_SUMMARY, `TLC runtime \`${manifest.id}\` from upstream \`${manifest.revision}\`\n`);
} finally {
  rmSync(workspace, { recursive: true, force: true });
}
