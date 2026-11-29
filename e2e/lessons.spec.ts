import { test, expect, type Page } from "@playwright/test";
import { introLessons } from "@/content/intro";
import { blockingQueueLessons } from "@/content/blocking-queue";
import { getSpecBySlug } from "@/lib/specs";
import { runJvmTlc, classifyTlcOutput } from "./tlc-runner";

const lessons = [...introLessons, ...blockingQueueLessons].filter((l) => l.spec && l.cfg);
const basePath = process.env.NEXT_PUBLIC_BASE_PATH || "";

test.beforeEach(async ({ context, baseURL }) => {
  await context.route("**/*", (route) =>
    new URL(route.request().url()).origin === baseURL ? route.continue() : route.abort(),
  );
});

async function runLesson(page: Page, config?: RegExp) {
  const run = page.getByRole("button", { name: /Run TLC/ });
  await run.click();
  if (config) await page.getByRole("button", { name: config }).click();
  await expect(run).toBeEnabled();
  return page.getByLabel("TLC output", { exact: true }).innerText();
}

test.describe("Lesson TLC regression", () => {
  for (const lesson of lessons) {
    test(`${lesson.section}/${lesson.slug} -> ${lesson.expect}`, async ({ page }) => {
      const [reference, output] = await Promise.all([
        runJvmTlc(lesson.spec, lesson.cfg),
        page.goto(`${basePath}/${lesson.section}/${lesson.slug}/`).then(() => runLesson(page)),
      ]);
      const { violated, completed, distinct } = classifyTlcOutput(output);
      const expected = classifyTlcOutput(reference.output);
      if (lesson.expect === "violation") {
        expect(expected.violated, reference.output).toBe(true);
        expect(violated, `expected a counterexample but none was reported:\n${output}`).toBe(true);
      } else {
        expect(reference.exitCode, reference.output).toBe(0);
        expect(expected.distinct, reference.output).toBeDefined();
        expect(violated, `unexpected counterexample:\n${output}`).toBe(false);
        expect(completed, `expected model checking to complete:\n${output}`).toBe(true);
        expect(distinct).toBe(expected.distinct);
      }
    });
  }

  test("another run uses the edited spec and reports its temporal violation", async ({ page }) => {
    const lesson = introLessons.find((l) => l.slug === "basic-operators")!;
    await page.goto(`${basePath}/intro/basic-operators/`);
    expect(await runLesson(page)).toMatch(/Model checking completed/);

    const spec = lesson.spec.replace(
      'light = "yellow"',
      'light \\in {"yellow", "green"}'
    );
    expect(spec).not.toBe(lesson.spec);
    const editor = page.locator(".cm-content:visible");
    await editor.press("ControlOrMeta+a");
    await page.keyboard.insertText(spec);
    expect(await runLesson(page)).toMatch(/(?:Action property|Temporal propert).*violated/);
  });

  test("missing runtime is explained and a later run can recover", async ({ page }) => {
    await page.route("**/tlc/manifest.json", (route) => route.fulfill({ status: 404 }), { times: 1 });
    await page.goto(`${basePath}/intro/basic-operators/`);
    expect(await runLesson(page)).toContain("TLC runtime manifest could not be loaded (HTTP 404)");
    expect(await runLesson(page)).toMatch(/Model checking completed/);
  });

  test("the single worker reads TLC registers and reports a liveness counterexample", async ({ page }) => {
    const spec = String.raw`---- MODULE Counter ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0 /\ TLCSet(1, TRUE)
Next == TLCGet(1) /\ x' = IF x = 2 THEN 0 ELSE x + 1
EventuallyTwo == <>(x = 2)
====`;
    const config = "INIT Init\nNEXT Next\nPROPERTY EventuallyTwo\n";

    await page.goto(`${basePath}/intro/basic-operators/`);
    const editor = page.locator(".cm-content:visible");
    await editor.press("ControlOrMeta+a");
    await page.keyboard.insertText(spec);
    await page.getByRole("button", { name: /\.cfg$/ }).click();
    await editor.press("ControlOrMeta+a");
    await page.keyboard.insertText(config);
    const [reference, output] = await Promise.all([runJvmTlc(spec, config), runLesson(page)]);
    for (const result of [reference.output, output]) {
      expect(result).toMatch(/Temporal property EventuallyTwo was violated/);
      expect(result).toContain("Stuttering");
      expect(classifyTlcOutput(result).distinct).toBe("3");
    }
  });

  test("an imported model resolves extra modules through the playground", async ({ page }) => {
    const example = getSpecBySlug("DieHard")!;
    const model = example.modules.find((module) => module.filename === "MCDieHarder.tla")!;
    const config = model.cfgFiles.find((cfg) => cfg.filename === "MCDieHarder.cfg")!;
    const extra = example.modules.filter((module) => module !== model).map(({ filename, content }) => ({
      name: filename, content,
    }));
    await page.goto(`${basePath}/specs/DieHard/`);
    const [reference, browser] = await Promise.all([
      runJvmTlc(model.content, config.content, extra),
      runLesson(page, /^MCDieHarder\.cfg spec:/),
    ]);
    expect(classifyTlcOutput(reference.output).violated, reference.output).toBe(true);
    expect(classifyTlcOutput(browser).violated, browser).toBe(true);
    expect(browser).toMatch(/Parsing file [^\n]*\/DieHarder\.tla/);
  });
});
