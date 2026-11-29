"use client";

import { useState, useCallback, useEffect, useRef } from "react";
import { runTlc, type ExtraModule } from "@/lib/tlc-runtime";

export interface TlcRunnerState {
  rawOutput: string;
  isRunning: boolean;
  isReady: boolean;
  outputOpen: boolean;
  setOutputOpen: (open: boolean) => void;
  run: (spec: string, cfg: string, extraModules?: ExtraModule[]) => void;
}

export function useTlcRunner(enabled = true): TlcRunnerState {
  const [rawOutput, setRawOutput] = useState("");
  const [isRunning, setIsRunning] = useState(false);
  const [outputOpen, setOutputOpen] = useState(false);
  const active = useRef<AbortController>();

  useEffect(() => () => active.current?.abort(), []);

  const run = useCallback(
    async (spec: string, config: string, extraModules: ExtraModule[] = []) => {
      if (!enabled || active.current) return;
      const controller = new AbortController();
      active.current = controller;
      setIsRunning(true);
      setRawOutput("");
      setOutputOpen(true);

      try {
        const exitCode = await runTlc(
          { spec, config, extraModules },
          {
            signal: controller.signal,
            onOutput: (text) => {
              if (!controller.signal.aborted) setRawOutput((prev) => prev + text);
            },
          },
        );
        if (!controller.signal.aborted) {
          setRawOutput((prev) => prev || `TLC finished with exit code ${exitCode} and no output.`);
        }
      } catch (err: unknown) {
        const message = err instanceof Error ? err.message : String(err);
        if (!controller.signal.aborted) setRawOutput((prev) => `${prev}Error: ${message}`);
      } finally {
        active.current = undefined;
        if (!controller.signal.aborted) setIsRunning(false);
      }
    },
    [enabled],
  );

  return { rawOutput, isRunning, isReady: enabled, outputOpen, setOutputOpen, run };
}
