import { mkdir, mkdtemp, rename, rm } from "node:fs/promises";
import { dirname, join, resolve } from "node:path";
import { parseArgs } from "node:util";
import { knownDifferences } from "./known-differences";

const project = resolve(import.meta.dir, "../..");
const working = join(project, "target/corpus");
const sampleDirectory = join(import.meta.dir, "samples");
const differenceKinds = ["signature", "instructions", "constants", "child_count"] as const;

type Differences = {
  prototypes: string[];
  counts: Record<(typeof differenceKinds)[number], number>;
};

type ReportRow = {
  path: string;
  status: string;
  binary_identical: boolean;
  differences: Differences["counts"];
  prototype_differences: { prototype: string }[];
};

const exact: Differences = {
  prototypes: [],
  counts: { signature: 0, instructions: 0, constants: 0, child_count: 0 },
};

async function compileSamples(scratch: string, compiler: string) {
  const version = Bun.spawnSync([compiler, "-v"]);
  const banner = version.stdout.toString() + version.stderr.toString();
  if (!version.success || !/\bLua 5\.1\.5\b/.test(banner)) {
    throw new Error(`The public baseline uses Lua 5.1.5. Set --luac to its compiler (${compiler}).`);
  }

  const chunks = join(scratch, "chunks");
  const samples = new Set([...new Bun.Glob("**/*.lua").scanSync({
    cwd: sampleDirectory,
    onlyFiles: true,
  })].map((path) => process.platform === "win32" ? path.replaceAll("\\", "/") : path).sort());
  if (!samples.size) throw new Error("No Lua samples found in the checked-in corpus");
  for (const path of knownDifferences.keys()) {
    if (!samples.has(path)) throw new Error(`Baseline refers to missing sample ${path}`);
  }
  const expected = new Map<string, Differences>();
  for (const variant of ["debug", "stripped"]) {
    const flags = variant === "stripped" ? ["-s"] : [];
    for (const sample of samples) {
      const path = `${variant}/${sample}c`;
      const output = join(chunks, path);
      await mkdir(dirname(output), { recursive: true });
      const result = Bun.spawnSync([compiler, ...flags, "-o", output, join(sampleDirectory, sample)]);
      if (!result.success) throw new Error(`Compile ${path}: ${result.stderr.toString().trim()}`);
      expected.set(path, knownDifferences.get(sample) ?? exact);
    }
  }
  return { chunks, expected };
}

function readReport(text: string) {
  const reports = new Map<string, Differences>();
  for (const line of text.split("\n")) {
    if (!line.trim()) continue;
    const row = JSON.parse(line) as ReportRow;
    if (typeof row.path !== "string" || !row.path) throw new Error("Missing chunk path in report");
    const path = process.platform === "win32" ? row.path.replaceAll("\\", "/") : row.path;
    if (reports.has(path)) throw new Error(`Duplicate report path ${path}`);
    if (!row.binary_identical || (row.status !== "identical" && row.status !== "different")) {
      throw new Error(`${path}: incompatible round trip (${row.status})`);
    }
    if (!Array.isArray(row.prototype_differences) ||
      differenceKinds.some((kind) => !Number.isInteger(row.differences?.[kind]))) {
      throw new Error(`${path}: expected a report from --roundtrip-details`);
    }
    reports.set(path, {
      prototypes: row.prototype_differences.map(({ prototype }) => prototype),
      counts: row.differences,
    });
  }
  if (!reports.size) throw new Error("No Lua chunks found in the corpus report");
  return reports;
}

function checkRegression(actual: Map<string, Differences>, expected: Map<string, Differences>) {
  const failures = [];
  for (const [path, baseline] of expected) {
    const entry = actual.get(path);
    if (!entry) {
      failures.push(`${path}: missing chunk`);
      continue;
    }
    const newPrototypes = entry.prototypes.filter((prototype) => !baseline.prototypes.includes(prototype));
    if (newPrototypes.length) failures.push(`${path}: newly differing prototypes ${newPrototypes.join(", ")}`);
    for (const kind of differenceKinds) {
      if (entry.counts[kind] > baseline.counts[kind]) {
        failures.push(`${path}: ${kind} differences rose from ${baseline.counts[kind]} to ${entry.counts[kind]}`);
      }
    }
  }
  for (const path of actual.keys()) {
    if (!expected.has(path)) failures.push(`${path}: unexpected chunk`);
  }
  if (failures.length) throw new Error(failures.join("\n"));
}

async function main() {
  const { values } = parseArgs({ options: {
    chunks: { type: "string" },
    luac: { type: "string" },
    baseline: { type: "string" },
    help: { type: "boolean", short: "h" },
  } });
  if (values.help) {
    console.log(`bun tests/corpus/run.ts [--luac PROGRAM]
bun tests/corpus/run.ts --chunks PATH [--luac PROGRAM] [--baseline REPORT.jsonl]`);
    return;
  }
  if (values.baseline && !values.chunks) throw new Error("--baseline requires --chunks");
  if (values.chunks === "") throw new Error("--chunks requires a nonempty path");

  const external = values.chunks ? resolve(values.chunks) : undefined;
  const program = values.luac ?? (external ? undefined : "luac5.1");
  const compiler = program && /[/\\]/.test(program) ? resolve(program) : program;
  const report = join(working, external ? "external.jsonl" : "samples.jsonl");
  const output = values.baseline ? join(dirname(report), "external-current.jsonl") : report;
  if (values.baseline && resolve(values.baseline) === output) {
    throw new Error("Move the baseline report to a separate path before comparing");
  }
  const baseline = values.baseline ? readReport(await Bun.file(values.baseline).text()) : undefined;

  await mkdir(working, { recursive: true });
  const scratch = await mkdtemp(join(working, "run-"));
  try {
    const { chunks, expected } = external
      ? { chunks: external, expected: baseline }
      : await compileSamples(scratch, compiler!);
    const child = Bun.spawn([
      "cargo", "run", "--quiet", "--locked", "--release", "--",
      "--roundtrip", "--roundtrip-details",
      ...(compiler ? ["--luac", compiler] : []), chunks,
    ], { cwd: project, stdout: "pipe", stderr: "inherit" });
    const text = await new Response(child.stdout).text();
    const exit = await child.exited;
    const staged = join(scratch, "report.jsonl");
    await Bun.write(staged, text);
    await rename(staged, output);
    console.log(`Report ${output}`);
    if (exit !== 0) throw new Error(`Round-trip command exited with status ${exit}`);

    const actual = readReport(text);
    if (expected) checkRegression(actual, expected);
    console.log(`Checked ${actual.size} chunks${expected ? " against the baseline" : ""}.`);
  } finally {
    await rm(scratch, { recursive: true, force: true });
  }
}

await main().catch((error: Error) => {
  console.error(error.message);
  process.exitCode = 1;
});
