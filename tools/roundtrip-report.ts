export const differenceKinds = ["signature", "instructions", "constants", "child_count"] as const;
export type DifferenceCounts = Record<(typeof differenceKinds)[number], number>;

type RoundtripRow = {
  path: string;
  status: "identical" | "different" | "different_number_model" | "error";
  binary_identical?: boolean;
  differences?: DifferenceCounts;
  prototype_differences?: { prototype: string }[];
  ir?: { indexed_match: boolean; resolved_match: boolean };
};

type Report = Map<string, RoundtripRow>;

const statuses = new Set(["identical", "different", "different_number_model", "error"]);

export function readRoundtripRows(text: string): Report {
  const rows: Report = new Map();
  for (const line of text.split("\n")) {
    if (!line.trim()) continue;
    const row = JSON.parse(line) as RoundtripRow | null;
    if (typeof row?.path !== "string" || !row.path) throw new Error("Missing chunk path in report");
    const path = process.platform === "win32" ? row.path.replaceAll("\\", "/") : row.path;
    if (rows.has(path)) throw new Error(`Duplicate report path ${path}`);
    if (!statuses.has(row.status) || (row.status !== "error" && typeof row.binary_identical !== "boolean")) {
      throw new Error(`Invalid round-trip result for ${path}`);
    }
    if (row.ir !== undefined &&
        (typeof row.ir?.indexed_match !== "boolean" || typeof row.ir?.resolved_match !== "boolean")) {
      throw new Error(`Invalid IR result for ${path}`);
    }
    if (row.prototype_differences !== undefined &&
        (!Array.isArray(row.prototype_differences) ||
          row.prototype_differences.some((entry) => typeof entry?.prototype !== "string"))) {
      throw new Error(`Invalid prototype differences for ${path}`);
    }
    rows.set(path, row);
  }
  if (!rows.size) throw new Error("No Lua chunks found in the corpus report");
  return rows;
}

function summarize(report: Report) {
  const statusCounts = { identical: 0, different: 0, different_number_model: 0, error: 0 };
  let identicalSerialization = 0;
  let differentSerialization = 0;
  const ir = { compared: 0, indexedMatches: 0, resolvedMatches: 0, differentBytecodeWithResolvedMatch: 0 };
  for (const row of report.values()) {
    statusCounts[row.status]++;
    if (row.binary_identical === true) identicalSerialization++;
    if (row.binary_identical === false) differentSerialization++;
    if (row.ir) {
      ir.compared++;
      ir.indexedMatches += Number(row.ir.indexed_match);
      ir.resolvedMatches += Number(row.ir.resolved_match);
      ir.differentBytecodeWithResolvedMatch += Number(row.status === "different" && row.ir.resolved_match);
    }
  }
  return {
    chunks: report.size,
    statuses: statusCounts,
    identicalSerialization,
    differentSerialization,
    ir: ir.compared ? ir : undefined,
  };
}

function matchChanges(before: Report, after: Report, match: (row: RoundtripRow) => boolean | undefined) {
  const gained = [];
  const lost = [];
  let compared = 0;
  for (const [path, row] of before) {
    const prior = match(row);
    const current = match(after.get(path)!);
    if (prior === undefined || current === undefined) continue;
    compared++;
    if (!prior && current) gained.push(path);
    if (prior && !current) lost.push(path);
  }
  return compared ? { compared, gained, lost } : undefined;
}

function compare(before: Report, after: Report) {
  const missing = [...before.keys()].filter((path) => !after.has(path));
  const added = [...after.keys()].filter((path) => !before.has(path));
  if (missing.length || added.length) {
    throw new Error(`Reports cover different chunks (${missing.length} missing, ${added.length} added)`);
  }
  const newlyDifferingPrototypes = [];
  for (const [path, row] of after) {
    const previous = before.get(path)?.prototype_differences;
    if (!previous || !row.prototype_differences) continue;
    const known = new Set(previous.map(({ prototype }) => prototype));
    const prototypes = row.prototype_differences
      .map(({ prototype }) => prototype)
      .filter((prototype) => !known.has(prototype));
    if (prototypes.length) newlyDifferingPrototypes.push({ path, prototypes });
  }
  return {
    before: summarize(before),
    after: summarize(after),
    exactBytecode: matchChanges(before, after, (row) => row.status === "identical"),
    binarySerialization: matchChanges(before, after, (row) => row.binary_identical),
    successfulRoundtrip: matchChanges(before, after, (row) => row.status === "identical" || row.status === "different"),
    indexedIr: matchChanges(before, after, (row) => row.ir?.indexed_match),
    resolvedIr: matchChanges(before, after, (row) => row.ir?.resolved_match),
    newlyDifferingPrototypes,
  };
}

if (import.meta.main) {
  const usage = "bun tools/roundtrip-report.ts REPORT.jsonl [AFTER.jsonl]";
  try {
    const args = Bun.argv.slice(2);
    if (args[0] === "--help" || args[0] === "-h") {
      console.log(usage);
    } else {
      const [beforePath, afterPath] = args;
      if (!beforePath || args.length > 2) throw new Error(usage);
      const before = readRoundtripRows(await Bun.file(beforePath).text());
      const result = afterPath
        ? compare(before, readRoundtripRows(await Bun.file(afterPath).text()))
        : summarize(before);
      console.log(JSON.stringify(result, null, 2));
    }
  } catch (error) {
    console.error((error as Error).message);
    process.exitCode = 1;
  }
}
