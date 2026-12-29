"""Compile one proof tree, audit the catalogue, then replay its exported proof closure."""
from pathlib import Path
import os
import re
import shutil
import subprocess as sp
import sys
import tempfile
import time

from catalog import AXIOMS, HUGHES, NCI3, NCI4, catalog
from incremental import environment, fingerprints, remaining, restore, save
from scheduler import sample, schedule
from toolchain import EXTRA, PINS, checkout, install, packages, version


IMPORT = re.compile(r"(?m)^[ \t]*(?:(?:public|meta|private|all)[ \t]+)*import[ \t]+(?:all[ \t]+)?([\w.]+)")
REPORT = re.compile(r"(?m)^'([^'\n]+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)")


def source(module):
    return Path(*module.split(".")).with_suffix(".lean")


def dependencies(files, upstream=None):
    """Order local sources. Only fetch the reachable part of a pinned upstream project."""
    graph, roots = {}, set()
    todo = list(files)
    while todo:
        name = todo.pop()
        deps = set()
        for m in IMPORT.findall(files[name].read_text(encoding="utf-8-sig")):
            prefix = m.split(".")[0]
            if m not in files and upstream and prefix == upstream[0]:
                files[m] = upstream[1] / source(m)
                todo.append(m)
            if m in files:
                deps.add(m)
            elif prefix in {"Mathlib", "Batteries", "Aesop", "Qq", "Plausible"}:
                roots.add(m)
            elif prefix not in {"Std", "Init", "Lean", "Lake"}:
                raise ValueError(f"Unresolved import {m} in {name}")
        graph[name] = sorted(deps)
    return graph, roots


def run_lean(args, cwd, threads=1):
    env = dict(os.environ, LEAN_NUM_THREADS=str(threads))
    result = sp.run(["lean", f"-j{threads}", *args], cwd=cwd, env=env, text=True,
                    stdout=sp.PIPE, stderr=sp.STDOUT)
    log = result.stdout
    if result.returncode or "declaration uses 'sorry'" in log or "sorryAx" in log:
        # Long #check outputs can bury early errors well before the log tail.
        errors = [line for line in log.splitlines() if "error:" in line or "sorry" in line]
        print(f"Lean exit status {result.returncode}")
        print("\n".join(errors)[:12000] if errors else log[-12000:])
        raise RuntimeError(f"Lean rejected {args[-1]} or reported an incomplete proof")
    return log


def build(work, files, graph, opts):

    def compile_one(module, threads):
        src = source(module)
        obj = src.with_suffix(".olean")
        (work / src).parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(files[module], work / src)
        run_lean([*opts, "-o", obj, src], work, threads)
        if not (work / obj).is_file():
            raise RuntimeError(f"No object for {module}")

    # A fixed startup cost plus source size estimates relative work, not seconds.
    weights = {m: 65536 + files[m].stat().st_size for m in graph}
    return schedule(graph, weights, compile_one)


def verify_report(results, log):
    observed = {}
    for name, deps in REPORT.findall(log):
        actual = frozenset(a.strip() for a in deps.split(",") if a.strip())
        if name in observed or not actual <= AXIOMS or results.get(name) != actual:
            raise ValueError(f"{name}: observed {sorted(actual)}, expected {results.get(name)}")
        observed[name] = actual
    if not results or results.keys() != observed.keys():
        raise ValueError(f"Missing axiom reports: {sorted(results.keys() - observed.keys())}")


def consumer(owners):
    # A group-wide import can make a name visible even when another file
    # defines it. Check Lean's module index instead of guessing from source text.
    modules = sorted(set(owners.values()))
    imports = "".join(f"import {m}\n" for m in modules)
    pairs = ",\n    ".join(f"(`{n}, `{owners[n]})" for n in sorted(owners))
    checks = "".join(f"#check @{n}\n#print axioms {n}\n" for n in sorted(owners))
    return "import Lean\n" + imports + """
open Lean in
run_cmd do
  let env ← getEnv
  let entries : Array (Name × Name) := #[
    """ + pairs + """
  ]
  for (declName, modName) in entries do
    let some owner := env.getModuleIdxFor? declName
      | throwError "Missing declaration {declName}"
    let some expected := env.getModuleIdx? modName
      | throwError "Missing module {modName}"
    unless owner.toNat == expected.toNat do
      throwError "{declName} is not defined in {modName}"

""" + checks


def audit(work, group):
    modules, names = sorted(set(group.owners.values())), sorted(group.results)
    if not modules or not names or group.owners.keys() != group.results.keys():
        raise ValueError("Refusing unscoped replay")
    probe = work / "CheckPublicResults.lean"
    probe.write_text(consumer(group.owners), encoding="utf8")
    log = run_lean([probe.name], work, int(os.environ.get("LEAN_NUM_THREADS", "1")))
    verify_report(group.results, log)
    print(f"Checked the names, defining modules and axiom sets of {len(names)} declarations")
    # The common CLI across all three pinned compilers. Bare leanchecker on
    # earlier versions can start a wide, parallel search of the module path.
    export = work / "checked.export"
    with export.open("xb") as output:
        sp.run(["leanexport", *modules, "--", *names], cwd=work, stdout=output, check=True)
    size = export.stat().st_size
    if not size:
        raise RuntimeError("Empty export")
    print(f"Replaying {size:,} bytes of exported declarations and dependencies")
    sp.run(["leanchecker", "--from-export", export.name], cwd=work, check=True)
    return size


def replay(work, groups, name):
    group = groups[name]
    v = version(name)
    install(work, v)
    files = dict(group.files)
    upstream = None
    if name in EXTRA:
        prefix, repo, rev = EXTRA[name]
        checkout(repo, rev, work / "upstream")
        upstream = prefix, work / "upstream"
    if name == NCI4:
        files.update(groups[NCI3].files)
    graph, roots = dependencies(files, upstream)
    libs = packages(work, v, roots, group.copies)
    output = work / "proof"
    output.mkdir()
    os.environ["LEAN_PATH"] = os.pathsep.join(map(str, [output, *libs]))
    print(f"{len(graph)} modules including prerequisites, "
          f"{shutil.disk_usage(work).free / 2**30:.1f} GiB free")
    start = time.monotonic()
    print(f"Runner budget before compilation: {sample()}")
    opts = ["-DautoImplicit=false", "-DrelaxedAutoImplicit=false"] if name == HUGHES else []
    env = environment(name, PINS[v], EXTRA.get(name), opts)
    keys = fingerprints(files, graph, env)
    archive = Path(os.environ["RUNNER_TEMP"]) / "lean-build.zip"
    reuse = restore(None if os.environ.get("FRESH") == "true" else archive, output, keys, graph)
    pending = remaining(graph, reuse)
    print(f"Build plan: {len(reuse)} reused, {len(pending)} to compile")
    jobs, threads = build(output, files, pending, opts)
    print(f"Compilation complete: {len(graph)} modules, {len(reuse)} reused")
    os.environ["LEAN_NUM_THREADS"] = str(max(1, sample().free_slots(0)))
    size = audit(output, group)
    elapsed = round(time.monotonic() - start)
    print(f"Verified {name} in {elapsed}s after setup")
    if os.environ.get("SAVE_BUILD") == "true":
        save(archive, output, keys)
    with open(os.environ["GITHUB_STEP_SUMMARY"], "a", encoding="utf8") as summary:
        print(f"### {name}\n\nLean {v} checked {len(group.files)} repository modules "
              f"and {len(files) - len(group.files)} prerequisites. "
              f"Rebuilt {len(pending)} and reused {len(reuse)} compiled modules. "
              f"{len(group.copies)} vendored Mathlib sources matched upstream. "
              f"Checked {len(group.results)} declarations and their axiom sets. "
              f"LeanChecker accepted {size:,} bytes in the proof export. "
              f"Compilation and replay took {elapsed}s. "
              f"Peak parallelism was {jobs} modules and {threads} compiler threads.", file=summary)


if __name__ == "__main__":
    if (sys.platform != "linux" or os.environ.get("GITHUB_ACTIONS") != "true"
            or os.environ.get("HOST_KIND") != "github-hosted"):
        sys.exit("Heavy replay is restricted to GitHub-hosted Linux runners")
    os.environ.update(LEAN_NUM_THREADS=str(max(1, sample().free_slots(0))), LEAN_ABORT_ON_PANIC="1")
    with tempfile.TemporaryDirectory(dir=os.environ["RUNNER_TEMP"]) as tmp:
        replay(Path(tmp), catalog(), sys.argv[1])
