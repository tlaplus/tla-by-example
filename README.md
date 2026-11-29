# TLA+ By Example

[![CI](../../actions/workflows/ci.yml/badge.svg)](../../actions/workflows/ci.yml)

An interactive website for learning TLA+ through guided examples with an in-browser model checker.

**Live at:** [tlabyexample.com](https://tlabyexample.com)

## What is this

A Next.js static site that teaches TLA+ specifications through two sections:

1. **Intro to TLA+** — step-by-step lessons on syntax, data structures, and TLC configuration
2. **BlockingQueue Tutorial** — an adaptation of [Markus Kuppe's BlockingQueue](https://github.com/lemmy/BlockingQueue) tutorial, walking through a concurrent bounded buffer spec commit by commit

Each lesson pairs an explanation with an interactive playground. TLC runs in a Web Worker using [GraalVM Web Image](https://www.graalvm.org/latest/reference-manual/web-image/). The site hosts the JavaScript and WebAssembly itself; your spec stays in your browser.

## Development

```bash
npm install
npm run tlc:setup # obtain the validated browser runtime (see below)
npm run dev       # start dev server at http://localhost:3000
npm test          # run jest tests
npm run build     # static export to out/
npm run test:e2e  # compare browser TLC in out/ with JVM TLC
```

Requires Node.js 24.

See [the lesson authoring guide](dev/lessons.md) for the Markdown format, lesson registration, expected outcomes, and BlockingQueue source alignment.

## Browser TLC builds and deployment

`npm run tlc:setup` downloads and verifies the deployed runtime, or builds it from source when the local build recipe differs. Before the first deployment it uses the pinned bootstrap revision. Source builds require Linux x86-64 with Git, curl, tar, and GCC. Pass `-- latest` for upstream's default-branch HEAD or `-- <commit>` for a specific revision. Playwright also needs a JVM, Chromium, and [Examples](https://github.com/tlaplus/Examples) at `Examples/` or `../Examples/`.

The browser requires Web Workers and a current WebAssembly engine with GC, exception handling, and typed function references. TLC uses one worker and temporary in-memory storage; run larger models or use checkpointing through VS Code. No model is submitted to a server.

The [Pages workflow](.github/workflows/pages.yml) refreshes TLC every Monday. It compares the exported site's browser results with JVM TLC from the same upstream revision before publishing and deploying. Deployments run one at a time and build `main` when their turn starts, so pushes don't discard a weekly refresh. The deployed `/tlc/manifest.json` identifies the active bundle.

Dispatch **Deploy to GitHub Pages** on `main` with `latest` to refresh on demand or `id:<runtime ID>` from a previous `tlc-…` release to roll back. Ordinary pushes keep the rollback while the runtime recipe is unchanged; the next successful weekly refresh replaces it. If deployment fails, choose **Re-run all jobs** rather than retrying an older export.

`tlc-runtime/browser.patch` adapts Java threading, management calls, and random-access I/O for state traces and liveness graphs. We redistribute the experimental Web Image compiler's output unmodified and without charge under the [GFTC](https://www.oracle.com/downloads/licenses/graal-free-license.html). TLA+ Tools and GraalVM notices ship with each bundle; `tlc-runtime/toolchain.env` pins the build tools.

## Full TLA+ tooling in the browser (GitHub Codespaces)

[![Open in GitHub Codespaces](https://github.com/codespaces/badge.svg)](https://codespaces.new/tlaplus/tla-by-example?quickstart=1)

Every playground has a **Run in VS Code** button next to **Run TLC** (which still runs TLC in the browser). It copies the current spec and config, including your edits, as a one-line command and opens this repository in a codespace (`.devcontainer/devcontainer.json`). Paste the command into the codespace's terminal: `scripts/run-in-codespace.mjs` writes the files to `playground/<section>/<lesson>/`, opens them in the editor and runs TLC. The codespace provides:

- VS Code in the browser with the [TLA+ extension](https://marketplace.visualstudio.com/items?itemName=tlaplus.vscode-ide) and Java for TLC
- every lesson exported to `lessons/<section>/<lesson>/<Module>.tla` and `.cfg`
- the [tlaplus/Examples](https://github.com/tlaplus/Examples) specifications in `Examples/`

In the editor, run **TLA+: Check model with TLC** for the interactive results and error-trace view. Codespaces usage is billed to the GitHub account that creates the codespace; personal accounts include a monthly free quota.

To point the button at a fork or branch (e.g. for a demo), build with `NEXT_PUBLIC_CODESPACES_REPO=owner/repo` and optionally `NEXT_PUBLIC_CODESPACES_REF=branch`.

To export the lessons locally:

```bash
npm run export-lessons
```
