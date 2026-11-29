import { createReadStream, statSync } from "node:fs";
import { createServer } from "node:http";
import { extname, resolve, sep } from "node:path";

const root = resolve("out");
const basePath = process.env.NEXT_PUBLIC_BASE_PATH || "";
const types = {
  ".css": "text/css",
  ".html": "text/html",
  ".js": "application/javascript",
  ".json": "application/json",
  ".svg": "image/svg+xml",
  ".wasm": "application/wasm",
};

createServer((request, response) => {
  try {
    const pathname = decodeURIComponent(new URL(request.url, "http://localhost").pathname);
    if (!pathname.startsWith(`${basePath}/`)) return response.writeHead(404).end();
    let path = resolve(root, `.${pathname.slice(basePath.length)}`);
    if (path !== root && !path.startsWith(`${root}${sep}`)) return response.writeHead(404).end();
    if (statSync(path).isDirectory()) path = resolve(path, "index.html");
    response.setHeader("Content-Type", types[extname(path)] || "application/octet-stream");
    response.setHeader("Content-Length", statSync(path).size);
    createReadStream(path).pipe(response);
  } catch (error) {
    if (error.code === "ENOENT") response.writeHead(404).end();
    else {
      console.error(error);
      response.writeHead(500).end();
    }
  }
}).listen(3099, "127.0.0.1");
