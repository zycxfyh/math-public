"""Select isolated proof trees, verify published checksums and read main results."""
from dataclasses import dataclass, field
from functools import cache
from hashlib import sha256
from pathlib import Path
import re

import yaml


ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / "lean"
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
COPIES = "native-mathlib-cache-source"
NCI3, NCI4 = "nci-height3", "nci-height4"
# Explicit new same-pin foreign module allowlist. NCI source-only legacy is separate.
FOREIGN = {}
RESERVED_PREFIXES = {"Init", "Std", "Lean", "Lake", "Mathlib", "Batteries", "Aesop", "Qq", "Plausible"}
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


def validate_foreign(groups):
    """Validate bindings globally, including consumers not selected for this run."""
    from graphlib import TopologicalSorter
    dependencies = {consumer: set(producers) for consumer, producers in FOREIGN.items()}
    if NCI3 in groups and NCI4 in groups:
        dependencies.setdefault(NCI4, set()).add(NCI3)
    TopologicalSorter(dependencies).prepare()
    for consumer, producers in FOREIGN.items():
        if consumer not in groups:
            raise ValueError(f"Missing foreign consumer {consumer}")
        for producer, modules in producers.items():
            if producer not in groups or producer == consumer:
                raise ValueError(f"Missing or invalid foreign producer {producer}")
            for module in modules:
                path = groups[producer].files.get(module)
                if (path is None or not path.is_file() or path.is_symlink() or
                        path.resolve() != path.absolute() or
                        not path.resolve().is_relative_to(LEAN / producer) or
                        module.split(".")[0] in RESERVED_PREFIXES):
                    raise ValueError(f"Unqualified foreign module {producer}:{module}")
                resolve_owner(groups, consumer, module)


def resolve_owner(groups, group, module):
    """Owner-relative explicit binding, shared by proof replay and Atlas."""
    owners = []
    if module in groups[group].files:
        owners.append(group)
    if group == NCI4 and NCI3 in groups and module in groups[NCI3].files:
        owners.append(NCI3)
    for producer, modules in FOREIGN.get(group, {}).items():
        if module in modules:
            if producer not in groups or module not in groups[producer].files:
                raise ValueError(f"Missing foreign module {producer}:{module}")
            owners.append(producer)
    if len(owners) > 1:
        raise ValueError(f"Ambiguous import {module} in {group}: {owners}")
    return owners[0] if owners else None
