"""Select isolated proof trees, verify published checksums and read main results."""
from collections import Counter
from dataclasses import dataclass, field
from functools import cache
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess

import yaml


ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / "lean"
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
COPIES = "native-mathlib-cache-source"
NCI3, NCI4 = "nci-height3", "nci-height4"
HUGHES = "hughes-normal65-onset"
WANG = "wang-wu-ore-trees"
HALF_CODE = "first-nonzero-half-code"
HALF_PHASE = re.compile(r"(?:[a-z0-9]+-)+435")
MANIFESTS = {"SHA256SUMS", "SHA256SUMS.txt", "SOURCE-SHA256SUMS.txt",
             "COMBINED-SOURCE-SHA256SUMS"}


def is_manifest(name):
    # Phase manifests such as K3SIX-SHA256SUMS are active source lists.
    # Archived *-CANDIDATE-* and *-DEPENDENCIES-* may list private objects.
    if name in MANIFESTS:
        return True
    if {"CANDIDATE", "DEPENDENCIES"}.intersection(name.split("-")):
        return False
    return re.fullmatch(r"(?:[A-Z0-9]+-)+SHA256SUMS", name) is not None


@dataclass
class Group:
    name: str
    files: dict[str, Path] = field(default_factory=dict)
    results: dict[str, frozenset[str]] = field(default_factory=dict)
    owners: dict[str, str] = field(default_factory=dict)
    copies: list[Path] = field(default_factory=list)


@cache
def independent(root):
    return ((root / "lean-toolchain").is_file() or
            ((root / "PIN.txt").is_file() and (root / "SOURCE-SHA256SUMS.txt").is_file()))


def tree(path):
    parts = path.relative_to(LEAN).parts
    # A nested project can select a different compiler or reuse module names.
    depth = 2 if len(parts) > 2 and independent(LEAN / parts[0] / parts[1]) else 1
    name = "/".join(parts[:depth])
    if not re.fullmatch(r"[a-z0-9][a-z0-9-]*(?:/[a-z0-9][a-z0-9-]*)?", name):
        raise ValueError(f"Unexpected proof tree {name}")
    return name


def catalog():
    groups = {}
    index = {}
    covered = set()
    for f in sorted(LEAN.rglob("*")):
        if ".lake" in f.parts or not f.is_file():
            continue
        if is_manifest(f.name):
            for line in f.read_text(encoding="utf-8-sig").splitlines():
                if not line.strip():
                    continue
                digest, filename = line.split(maxsplit=1)
                source = (f.parent / filename.lstrip("*")).resolve()
                if not source.is_relative_to(LEAN) or sha256(source.read_bytes()).hexdigest() != digest:
                    raise ValueError(f"Checksum mismatch in {f.name} for {filename}")
                covered.add(source)
        if f.suffix != ".lean":
            continue
        name = tree(f)
        g = groups.setdefault(name, Group(name))
        rel = f.relative_to(LEAN / name)
        if rel.parts[0] == COPIES:
            g.copies.append(f)
            continue
        if name == HALF_CODE and rel.as_posix() == "HLOrbitGridAudit.lean":
            # The earlier probe has only examples and #print commands. Stage it
            # under a distinct name so both audits compile, leaving the later
            # declaration-bearing module at its published import name.
            rel = Path("PreimageChecks") / rel
        elif rel.parts[0] in ("n6", "proof") or (name == HALF_CODE and HALF_PHASE.fullmatch(rel.parts[0])):
            rel = Path(*rel.parts[1:])
        module = ".".join(rel.with_suffix("").parts)
        if module in g.files or not re.fullmatch(r"\w+(?:\.\w+)*", module):
            raise ValueError(f"Invalid or duplicate module {f}")
        g.files[module] = f
        index[f.relative_to(LEAN).as_posix()] = (g, module)
    missing = [p for g in groups.values() for p in [*g.files.values(), *g.copies] if p not in covered]
    if missing:
        raise ValueError(f"Lean sources missing from current checksums: {missing[:5]}")

    rows = yaml.safe_load((LEAN / "formalization.yaml").read_text(encoding="utf8"))["status"]["main_results"]
    for row in rows:
        g, module = index[row["file"]]
        name = row["declaration"]
        if not isinstance(row["axioms"], list):
            raise ValueError(f"An explicit list of axioms is required for {name}")
        axioms = frozenset(row["axioms"])
        if (name in g.results or not re.fullmatch(r"\w+(?:\.\w+)*", name)
                or row["sorry_count"] != 0 or not axioms <= AXIOMS):
            raise ValueError(f"Invalid result {name} in {g.name}")
        g.results[name] = axioms
        g.owners[name] = module
    if not groups or any(not g.results for g in groups.values()):
        raise ValueError("Every group must have explicit checker targets")
    return groups


CATALOGUE = "lean/formalization.yaml"


def result_delta(groups, before, after):
    """Compare multisets of complete rows. Moves affect both owners."""
    def rows(doc):
        return Counter((row["file"], json.dumps(row, sort_keys=True))
                       for row in doc["status"]["main_results"])

    try:
        old, new = rows(before), rows(after)
        changed = (old - new) + (new - old)
        result = set()
        for filename, _ in changed:
            path = LEAN / filename
            if not path.is_file() or not path.resolve().is_relative_to(LEAN):
                return set(groups)
            name = tree(path)
            if name not in groups:
                return set(groups)
            result.add(name)
        return result
    except (KeyError, TypeError, ValueError, OSError):
        return set(groups)


def select(groups, changed, catalogue_changes=None):
    chosen = set()
    for path in changed:
        if path == CATALOGUE and catalogue_changes is not None:
            chosen.update(catalogue_changes)
            continue
        if path == "ci/README.md" or re.fullmatch(r"ci/test_\w+\.py", path):
            continue  # The plan still runs the complete test suite.
        if path.startswith("ci/") or path == ".github/workflows/lean.yml":
            return set(groups)
        if path == "lean/README.md":
            guide = ROOT / path
            if guide.is_file() and not guide.is_symlink():
                continue  # Generated navigation; Atlas independently checks it.
        if not path.startswith("lean/"):
            continue
        # Treat unknown, removed or shared files conservatively.
        if path.count("/") < 2:
            return set(groups)
        name = tree(ROOT / path)
        if name not in groups:
            return set(groups)
        chosen.add(name)
    if NCI3 in chosen:
        chosen.add(NCI4)
    return chosen


def plan(groups):
    if os.environ.get("GITHUB_EVENT_NAME") == "pull_request":
        base = os.environ["BASE_SHA"]
        if not re.fullmatch("[0-9a-f]{40}", base):
            raise ValueError("Missing PR base")
        delta = subprocess.check_output(["git", "diff", "--name-only", "-z", "--no-renames",
                                         base, "HEAD"], cwd=ROOT)
        changed = delta.decode("utf8").split("\0")
        owners = None
        if CATALOGUE in changed:
            old = subprocess.run(["git", "show", f"{base}:{CATALOGUE}"], cwd=ROOT,
                                 stdout=subprocess.PIPE)
            if old.returncode == 0:
                try:
                    owners = result_delta(groups, yaml.safe_load(old.stdout),
                                          yaml.safe_load((ROOT / CATALOGUE).read_bytes()))
                except yaml.YAMLError:
                    pass  # A missing or unreadable base catalogue selects all groups.
        chosen = select(groups, changed, owners)
    else:
        target = os.environ.get("PROOF_GROUP") or "all"
        chosen = set(groups) if target == "all" else {target}
        if not chosen <= groups.keys():
            raise ValueError("Choose all or a proof tree listed by the plan")
    # Give both the small controls and long-running proof trees an early slot.
    order = sorted(chosen, key=lambda name: (name not in {NCI3, "p077-pfree-without-integers"},
                                             -len(groups[name].files), name))
    print(f"Verified {sum(len(g.files) + len(g.copies) for g in groups.values())} sources, "
          f"{sum(len(g.results) for g in groups.values())} declarations across {len(groups)} groups")
    for name in order:
        print(f"{name} ({len(groups[name].files)} modules, {len(groups[name].results)} results)")
    if "GITHUB_OUTPUT" in os.environ:
        with open(os.environ["GITHUB_OUTPUT"], "a", encoding="utf8") as output:
            print("groups=" + json.dumps(order), file=output)


if __name__ == "__main__":
    plan(catalog())
