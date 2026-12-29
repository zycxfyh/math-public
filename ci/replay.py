"""Compile one proof tree, audit the catalogue, then replay its exported proof closure."""
from graphlib import TopologicalSorter
from pathlib import Path
import os
import re
import shutil
import subprocess as sp
import sys
import tempfile
import time

from catalog import AXIOMS, HUGHES, NCI3, NCI4, catalog
from toolchain import EXTRA, checkout, install, packages, version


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
    return list(TopologicalSorter(dict(sorted(graph.items()))).static_order()), roots


def run_lean(args, cwd):
    result = sp.run(["lean", "-j1", *args], cwd=cwd, text=True,
                    stdout=sp.PIPE, stderr=sp.STDOUT)
    log = result.stdout
    if result.returncode or "declaration uses 'sorry'" in log or "sorryAx" in log:
        print(log[-12000:])
        raise RuntimeError(f"Lean rejected {args[-1]} or reported an incomplete proof")
    return log


def build(work, files, order, group):
    opts = ["-DautoImplicit=false", "-DrelaxedAutoImplicit=false"] if group == HUGHES else []
    for i, module in enumerate(order, 1):
        src = source(module)
        obj = src.with_suffix(".olean")
        (work / src).parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(files[module], work / src)
        print(f"[{i}/{len(order)}] {module}")
        run_lean([*opts, "-o", obj, src], work)
        if not (work / obj).is_file():
            raise RuntimeError(f"No object for {module}")


def verify_report(results, log):
    observed = {}
    for name, deps in REPORT.findall(log):
        actual = frozenset(a.strip() for a in deps.split(",") if a.strip())
        if name in observed or not actual <= AXIOMS or results.get(name) != actual:
            raise ValueError(f"{name}: observed {sorted(actual)}, expected {results.get(name)}")
        observed[name] = actual
    if not results or results.keys() != observed.keys():
        raise ValueError(f"Missing axiom reports: {sorted(results.keys() - observed.keys())}")


def audit(work, group):
    modules, names = sorted(group.imports), sorted(group.results)
    if not modules or not names:
        raise ValueError("Refusing unscoped replay")
    probe = work / "CheckPublicResults.lean"
    probe.write_text("".join(f"import {m}\n" for m in modules) + "\n" +
                     "".join(f"#check @{n}\n#print axioms {n}\n" for n in names), encoding="utf8")
    log = run_lean([probe.name], work)
    verify_report(group.results, log)
    print(f"Checked the names and axiom sets of {len(names)} declarations")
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
    order, roots = dependencies(files, upstream)
    libs = packages(work, v, roots, group.copies)
    output = work / "proof"
    output.mkdir()
    os.environ["LEAN_PATH"] = os.pathsep.join(map(str, [output, *libs]))
    print(f"{len(order)} modules including prerequisites, "
          f"{shutil.disk_usage(work).free / 2**30:.1f} GiB free")
    start = time.monotonic()
    build(output, files, order, name)
    size = audit(output, group)
    elapsed = round(time.monotonic() - start)
    print(f"Verified {name} in {elapsed}s after setup")
    with open(os.environ["GITHUB_STEP_SUMMARY"], "a", encoding="utf8") as summary:
        print(f"### {name}\n\nLean {v} compiled {len(group.files)} repository modules "
              f"and {len(files) - len(group.files)} prerequisites. "
              f"{len(group.copies)} vendored Mathlib sources matched upstream. "
              f"Checked {len(group.results)} declarations and their axiom sets. "
              f"LeanChecker accepted {size:,} bytes in the proof export. "
              f"Compilation and replay took {elapsed}s.", file=summary)


if __name__ == "__main__":
    if (sys.platform != "linux" or os.environ.get("GITHUB_ACTIONS") != "true"
            or os.environ.get("HOST_KIND") != "github-hosted"):
        sys.exit("Heavy replay is restricted to GitHub-hosted Linux runners")
    os.environ.update(LEAN_NUM_THREADS="1", LEAN_ABORT_ON_PANIC="1")
    with tempfile.TemporaryDirectory(dir=os.environ["RUNNER_TEMP"]) as tmp:
        replay(Path(tmp), catalog(), sys.argv[1])
