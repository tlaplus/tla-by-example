/**
 * @jest-environment jsdom
 */
import { act, renderHook } from "@testing-library/react";
import { useTlcRunner } from "@/lib/useTlcRunner";
import { runTlc } from "@/lib/tlc-runtime";

jest.mock("@/lib/tlc-runtime", () => ({ runTlc: jest.fn() }));
const runTlcMock = jest.mocked(runTlc);

beforeEach(() => runTlcMock.mockReset());

it("streams output, ignores an overlapping run, and accepts a new run after a failure", async () => {
  let fail!: (error: Error) => void;
  runTlcMock.mockImplementationOnce((_, options) => {
    options.onOutput("Computing initial states...\n");
    return new Promise((_, reject) => { fail = reject; });
  });
  runTlcMock.mockImplementationOnce(async (_, { onOutput }) => {
    onOutput("Model checking completed.\n");
    return 0;
  });
  const { result } = renderHook(() => useTlcRunner());

  act(() => {
    result.current.run("first spec", "first cfg");
    result.current.run("overlapping spec", "first cfg");
  });

  expect(runTlcMock).toHaveBeenCalledTimes(1);
  expect(result.current.rawOutput).toContain("Computing initial states");
  expect(result.current.outputOpen).toBe(true);

  await act(async () => fail(new Error("worker interrupted")));
  expect(result.current.rawOutput).toContain("worker interrupted");
  expect(result.current.isRunning).toBe(false);

  await act(async () => result.current.run("updated spec", "updated cfg"));
  expect(runTlcMock.mock.calls[1][0]).toMatchObject({ spec: "updated spec", config: "updated cfg" });
  expect(result.current.rawOutput).toBe("Model checking completed.\n");
});

it("aborts execution when the owning playground unmounts", () => {
  runTlcMock.mockImplementationOnce(() => new Promise(() => {}));
  const { result, unmount } = renderHook(() => useTlcRunner());
  act(() => { result.current.run("spec", "cfg"); });
  const { signal } = runTlcMock.mock.calls[0][1];
  expect(signal.aborted).toBe(false);
  unmount();
  expect(signal.aborted).toBe(true);
});
