import { stat } from "node:fs/promises";
import { isAbsolute, relative, resolve, sep } from "node:path";
import { parseArgs } from "node:util";

const usage = `bun tools/compare-runtime.ts [--lua PROGRAM] EXERCISE.lua ORIGINAL RECOVERED
bun tools/compare-runtime.ts [--lua PROGRAM] --paths FILE EXERCISE.lua ORIGINAL_DIR RECOVERED_DIR`;

function inputPath(root: string, path: string) {
  const file = resolve(root, path);
  const local = relative(root, file);
  if (isAbsolute(path) || !local || local === ".." || local.startsWith(`..${sep}`) || isAbsolute(local)) {
    throw new Error(`Expected a file relative to the input directory (${path})`);
  }
  return file;
}

async function main() {
  const { values, positionals } = parseArgs({
    allowPositionals: true,
    options: {
      lua: { type: "string" },
      paths: { type: "string" },
      help: { type: "boolean", short: "h" },
    },
  });
  if (values.help) {
    console.log(usage);
    return;
  }
  const [exercisePath, original, recovered] = positionals;
  if (positionals.length !== 3 || !exercisePath || !original || !recovered || values.paths === "") {
    throw new Error(usage);
  }
  const program = values.lua ?? "lua5.1";
  const lua = Bun.which(program);
  if (!lua) throw new Error(`Could not find Lua interpreter ${program}`);
  const exercise = resolve(exercisePath);
  if (!(await stat(exercise)).isFile()) throw new Error(`Expected an exercise file (${exercise})`);

  let cases;
  if (values.paths) {
    const paths = (await Bun.file(values.paths).text()).split(/\r?\n/).filter((path) => path.length);
    if (!paths.length || new Set(paths).size !== paths.length) {
      throw new Error("The path list must contain distinct relative file paths");
    }
    cases = paths.map((path) => ({
      path,
      original: inputPath(original, path),
      recovered: inputPath(recovered, path),
    }));
  } else {
    cases = [{ path: original, original: resolve(original), recovered: resolve(recovered) }];
  }

  let matched = 0;
  const different = [];
  const failed = [];
  for (const entry of cases) {
    const [beforeFile, afterFile] = await Promise.all([stat(entry.original), stat(entry.recovered)]);
    if (!beforeFile.isFile() || !afterFile.isFile()) throw new Error(`Expected two input files for ${entry.path}`);
    const before = Bun.spawnSync([lua, exercise, entry.original], { stdin: "ignore" });
    const after = Bun.spawnSync([lua, exercise, entry.recovered], { stdin: "ignore" });
    if (!before.success || !after.success) {
      failed.push({
        path: entry.path,
        originalExit: before.exitCode,
        recoveredExit: after.exitCode,
        originalError: before.stderr.toString().trim(),
        recoveredError: after.stderr.toString().trim(),
      });
    } else if (before.stdout.equals(after.stdout)) {
      matched++;
    } else {
      different.push(entry.path);
    }
  }
  console.log(JSON.stringify({ cases: cases.length, matched, different, failed }, null, 2));
  if (different.length || failed.length) process.exitCode = 1;
}

await main().catch((error: Error) => {
  console.error(error.message);
  process.exitCode = 1;
});
