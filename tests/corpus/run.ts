import { mkdir, mkdtemp, rename, rm } from "node:fs/promises";
import { dirname, join, resolve } from "node:path";
import { parseArgs } from "node:util";
import { generatedSamples } from "./generated/cases";
import generatedLua512Differences from "./generated/known-differences-5.1.2.json";
import generatedDifferences from "./generated/known-differences.json";
import sampleLua512Differences from "./samples/known-differences-5.1.2.json";
import sampleDifferences from "./samples/known-differences.json";

const project = resolve(import.meta.dir, "../..");
const working = join(project, "target/corpus");
const sampleDirectory = join(import.meta.dir, "samples");
const differenceKinds = ["signature", "instructions", "constants", "child_count"] as const;
const defaultLuaVersion = "5.1.5";

type Differences = {
  prototypes: string[];
  counts: Record<(typeof differenceKinds)[number], number>;
};

type SourceCorpus = "luarocks" | "generated";
type LuaVersion = typeof defaultLuaVersion | "5.1.2";
type DifferenceGroup = Differences & { samples: string[] };
type RoundtripInput = { chunks: string; expected?: Map<string, Differences> };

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

function readBaseline(groups: DifferenceGroup[]) {
  const baseline = new Map<string, Differences>();
  for (const { samples, prototypes, counts } of groups) {
    for (const path of samples) {
      if (baseline.has(path)) throw new Error(`Duplicate baseline entry ${path}`);
      baseline.set(path, { prototypes, counts });
    }
  }
  return baseline;
}

async function compileSamples(scratch: string, compiler: string, corpus: SourceCorpus, version: LuaVersion) {
  const chunks = join(scratch, "chunks");
  const samples = new Map<string, string>();
  const directories = new Set<string>();
  async function prepareParent(file: string) {
    const directory = dirname(file);
    if (directories.has(directory)) return;
    await mkdir(directory, { recursive: true });
    directories.add(directory);
  }

  if (corpus === "generated") {
    for (const { path, source } of generatedSamples()) {
      if (samples.has(path)) throw new Error(`Duplicate corpus sample ${path}`);
      const file = join(scratch, "sources", path);
      await prepareParent(file);
      await Bun.write(file, source);
      samples.set(path, file);
    }
  } else {
    for (const file of new Bun.Glob("**/*.lua").scanSync({ cwd: sampleDirectory, onlyFiles: true })) {
      const path = process.platform === "win32" ? file.replaceAll("\\", "/") : file;
      samples.set(path, join(sampleDirectory, path));
    }
  }
  if (!samples.size) throw new Error("No Lua samples found in the selected corpus");

  const baseline = readBaseline(corpus === "generated" ? generatedDifferences : sampleDifferences);
  if (version === "5.1.2") {
    const overrides = readBaseline(corpus === "generated" ? generatedLua512Differences : sampleLua512Differences);
    for (const [path, differences] of overrides) baseline.set(path, differences);
  }
  for (const path of baseline.keys()) {
    if (!samples.has(path)) throw new Error(`Baseline refers to missing sample ${path}`);
  }

  const expected = new Map<string, Differences>();
  for (const variant of ["debug", "stripped"]) {
    const flags = variant === "stripped" ? ["-s"] : [];
    for (const [sample, source] of samples) {
      const path = `${variant}/${sample}c`;
      const output = join(chunks, path);
      await prepareParent(output);
      const result = Bun.spawnSync([compiler, ...flags, "-o", output, source]);
      if (!result.success) throw new Error(`Compile ${path}: ${result.stderr.toString().trim()}`);
      expected.set(path, baseline.get(sample) ?? exact);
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

async function runRoundtrip(
  report: string,
  compiler: string | undefined,
  prepare: (scratch: string) => RoundtripInput | Promise<RoundtripInput>,
) {
  await mkdir(working, { recursive: true });
  const scratch = await mkdtemp(join(working, "run-"));
  const output = join(working, report);
  try {
    const { chunks, expected } = await prepare(scratch);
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

async function runFixtures() {
  const child = Bun.spawn([
    "cargo", "test", "--quiet", "--locked", "--test", "roundtrip", "--", "--nocapture",
  ], { cwd: project, stdout: "inherit", stderr: "inherit" });
  const exit = await child.exited;
  if (exit !== 0) throw new Error(`Fixture tests exited with status ${exit}`);
}

const usage = `bun tests/corpus/run.ts <luarocks|generated|all> [--lua-version 5.1.5|5.1.2] [--luac PROGRAM]
bun tests/corpus/run.ts fixtures
bun tests/corpus/run.ts bytecode PATH [--luac PROGRAM] [--baseline REPORT.jsonl]`;

async function main() {
  const { positionals, values } = parseArgs({ allowPositionals: true, options: {
    chunks: { type: "string" },
    luac: { type: "string" },
    "lua-version": { type: "string" },
    baseline: { type: "string" },
    help: { type: "boolean", short: "h" },
  } });
  if (values.help) {
    console.log(usage);
    return;
  }

  const [corpus = values.chunks !== undefined ? "bytecode" : "", input, ...extra] = positionals;
  const compiler = values.luac && /[/\\]/.test(values.luac) ? resolve(values.luac) : values.luac;
  const requestedVersion = values["lua-version"];
  if (compiler === "" || values.baseline === "") throw new Error("Options require a nonempty path");
  if (extra.length || (input !== undefined && corpus !== "bytecode")) throw new Error(usage);
  if (corpus === "bytecode") {
    if (requestedVersion !== undefined) throw new Error("Select the bytecode compiler with --luac");
    if (input !== undefined && values.chunks !== undefined) throw new Error("Provide one bytecode path");
    const path = input ?? values.chunks;
    if (!path) throw new Error("The bytecode corpus requires a file or directory");
    const report = values.baseline ? "external-current.jsonl" : "external.jsonl";
    if (values.baseline && resolve(values.baseline) === join(working, report)) {
      throw new Error("Move the baseline report to a separate path before comparing");
    }
    const expected = values.baseline ? readReport(await Bun.file(values.baseline).text()) : undefined;
    await runRoundtrip(report, compiler, () => ({ chunks: resolve(path), expected }));
    return;
  }
  if (values.baseline !== undefined || values.chunks !== undefined) {
    throw new Error("--baseline and --chunks require a bytecode run");
  }
  if (corpus === "fixtures") {
    if (compiler !== undefined || requestedVersion !== undefined) {
      throw new Error("The fixtures corpus uses the bundled Lua 5.1.5 compiler");
    }
    await runFixtures();
    return;
  }
  if (corpus !== "luarocks" && corpus !== "generated" && corpus !== "all") throw new Error(usage);

  const version = requestedVersion ?? defaultLuaVersion;
  if (version !== "5.1.2" && version !== defaultLuaVersion) {
    throw new Error("Supported corpus Lua versions are 5.1.5 and 5.1.2");
  }
  const sourceProgram = compiler ?? (version === defaultLuaVersion ? "luac5.1" : "luac5.1.2");
  const sourceCompiler = Bun.which(sourceProgram);
  if (!sourceCompiler) throw new Error(`Could not find ${sourceProgram}. Set --luac to a Lua ${version} compiler.`);
  const probe = Bun.spawnSync([sourceCompiler, "-v"]);
  const banner = probe.stdout.toString() + probe.stderr.toString();
  const detectedVersion = banner.match(/\bLua (5\.1\.\d+)\b/)?.[1];
  if (!probe.success || detectedVersion !== version) {
    throw new Error(`Expected Lua ${version} from ${sourceCompiler}. Set --luac to a matching compiler.`);
  }

  const sources: SourceCorpus[] = corpus === "all" ? ["luarocks", "generated"] : [corpus];
  for (const name of sources) {
    console.log(`Running ${name} corpus with Lua ${version}`);
    const reportName = version === defaultLuaVersion ? name : `${name}-${version}`;
    await runRoundtrip(`${reportName}.jsonl`, sourceCompiler, (scratch) =>
      compileSamples(scratch, sourceCompiler, name, version));
  }
  if (corpus === "all") {
    console.log("Running fixtures corpus");
    await runFixtures();
  }
}

await main().catch((error: Error) => {
  console.error(error.message);
  process.exitCode = 1;
});
