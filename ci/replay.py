"""Compile one proof tree, audit the catalogue, then replay its exported proof closure."""
from pathlib import Path
import os
import json
import re
import shutil
import subprocess as sp
import sys
import tempfile
import time

from catalog import AXIOMS, HUGHES, NCI3, NCI4, LEAN, tree, catalog
import catalog as catalogue
from incremental import environment, fingerprints, remaining, restore, save
from scheduler import sample, schedule
from toolchain import EXTRA, PINS, checkout, install, packages, version
from ordinary_publication import try_qualified_ordinary


IMPORT = re.compile(r"(?m)^[ \t]*(?:(?:public|meta|private|all)[ \t]+)*import[ \t]+(?:all[ \t]+)?([\w.]+)")
REPORT = re.compile(r"(?m)^'([^'\n]+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)")


def source(module):
    return Path(*module.split(".")).with_suffix(".lean")


def native_imports(path):
    """Exact pinned compiler header parser, not elaboration or path resolution."""
    result = sp.run(["lean", "--deps-json", str(path)], text=True,
                    stdout=sp.PIPE, stderr=sp.PIPE, timeout=90)
    if result.returncode:
        raise ValueError(f"Native header parser rejected {path}: {result.stderr}")
    try:
        items = json.loads(result.stdout)["imports"]
        if not isinstance(items, list) or len(items) != 1:
            raise ValueError("Expected one result")
        item = items[0]
        if item["errors"] != []:
            raise ValueError(f"Native header errors: {item['errors']}")
        h = item["result"]
        if type(h["isModule"]) is not bool or not isinstance(h["imports"], list):
            raise ValueError("Invalid header")
        for row in h["imports"]:
            if not re.fullmatch(r"\w+(?:\.\w+)*", row["module"]):
                raise ValueError("Unsupported module name")
            if any(type(row[k]) is not bool for k in ("importAll", "isExported", "isMeta")):
                raise ValueError("Invalid import flag")
        return [row["module"] for row in h["imports"]]
    except (KeyError, TypeError, ValueError) as error:
        raise ValueError(f"Invalid native header report for {path}: {error}") from error


def navigation_imports(path):
    """Existing Python-only navigation preview. Never used for replay."""
    return IMPORT.findall(path.read_text(encoding="utf-8-sig"))


def dependencies(files, upstream=None, *, header, groups=None, group=None, origins=None):
    """Resolve each file in its original owner; flatten only unambiguous closure."""
    graph, roots = {}, set()
    todo = list(files)
    origins = dict(origins or {})
    upstream_names = set()
    while todo:
        name = todo.pop()
        deps = set()
        path = files[name]
        if not path.is_file() or path.is_symlink() or path.resolve() != path.absolute():
            raise ValueError(f"Invalid source for {name}: {path}")
        for m in header(path):
            prefix = m.split(".")[0]
            # Local adapters may share an upstream prefix (e.g. RunGameZ),
            # but may not shadow an actual pinned module. An upstream source
            # must not silently import a repository-owned staged module.
            if m in files and m not in upstream_names and (
                    name in upstream_names or
                    (upstream and prefix == upstream[0]
                     and (upstream[1] / source(m)).is_file())):
                raise ValueError(f"Upstream/local module shadow: {m} in {name}")
            owner = (catalogue.resolve_owner(groups, origins[name], m)
                     if groups is not None and name in origins else None)
            if owner is not None:
                if upstream and prefix == upstream[0] and (upstream[1] / source(m)).is_file():
                    raise ValueError(f"Upstream/local module shadow: {m} in {name}")
                if owner != group and prefix in catalogue.RESERVED_PREFIXES:
                    raise ValueError(f"Foreign module uses reserved package prefix: {m}")
                if m in files and origins.get(m) != owner:
                    raise ValueError(f"Owner collision for {m}: {origins.get(m)}, {owner}")
                if m not in files:
                    if owner != group and not (group == NCI4 and owner == NCI3):
                        if (version(owner) != version(group) or EXTRA.get(owner) != EXTRA.get(group)
                                or (owner == HUGHES) != (group == HUGHES)):
                            raise ValueError(f"Incompatible foreign source context: {owner}")
                    files[m] = groups[owner].files[m]
                    origins[m] = owner
                    todo.append(m)
            elif groups is not None and name in origins and m in files and m in origins:
                raise ValueError(f"Unauthorized cross-owner import {m} in {name}")
            if m not in files and upstream and prefix == upstream[0]:
                files[m] = upstream[1] / source(m)
                upstream_names.add(m)
                todo.append(m)
            if m in files:
                deps.add(m)
            elif prefix in {"Mathlib", "Batteries", "Aesop", "Qq", "Plausible"}:
                roots.add(m)
            elif prefix not in {"Std", "Init", "Lean", "Lake"}:
                raise ValueError(f"Unresolved import {m} in {name}")
        graph[name] = sorted(deps)
    from graphlib import TopologicalSorter
    tuple(TopologicalSorter(graph).static_order())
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


def source_identities(files, upstream, group):
    """Stable checkout-independent identities; never accept unbound source roots."""
    ids = {}
    base = LEAN.resolve()
    upstream_root = upstream[1].resolve() if upstream else None
    for name, path in files.items():
        real = path.resolve()
        if not path.is_file() or path.is_symlink() or real != path.absolute():
            raise ValueError(f"Invalid source for {name}: {path}")
        if real.is_relative_to(base):
            ids[name] = ("repo", tree(real), real.relative_to(base).as_posix())
        elif upstream_root is not None and real.is_relative_to(upstream_root):
            ids[name] = ("upstream", EXTRA[group], real.relative_to(upstream_root).as_posix())
        else:
            raise ValueError(f"Unbound source for {name}: {path}")
    return ids


def replay(work, groups, name):
    group = groups[name]
    v = version(name)
    install(work, v)
    catalogue.validate_foreign(groups)
    qualified = try_qualified_ordinary(work, groups, name, catalogue, sys.modules[__name__], v, PINS)
    if qualified is None:
        files = dict(group.files)
        origins = dict.fromkeys(files, name)
        upstream = None
        if name in EXTRA:
            prefix, repo, rev = EXTRA[name]
            checkout(repo, rev, work / "upstream")
            upstream = prefix, work / "upstream"
        if name == NCI4:
            # Historical cross-pin SOURCE-only recompilation under NCI4's pin.
            if set(files) & set(groups[NCI3].files):
                raise ValueError("NCI source ownership collision")
            files.update(groups[NCI3].files)
            origins.update(dict.fromkeys(groups[NCI3].files, NCI3))
        graph, roots = dependencies(files, upstream, header=native_imports,
                                    groups=groups, group=name, origins=origins)
    else:
        delta, group, files, graph, roots = qualified
        upstream = None
        print(f"Historical unchanged requests: {len(delta.inherited)}; fresh required requests: {len(delta.fresh)}")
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
    keys = fingerprints(files, graph, env, source_ids=source_identities(files, upstream, name))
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
