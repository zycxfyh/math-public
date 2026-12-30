"""Install one pinned Linux compiler and only the Mathlib modules used by a job."""
from hashlib import file_digest, sha256
import json
from pathlib import Path
import os
import subprocess as sp
import tomllib

from catalog import HALF_CODE, HUGHES, LEAN, NCI3, WANG


# Linux x86_64 release digest, Lean commit, Mathlib commit.
PINS = {
    "4.35.0": (
        "7289597a44543246c9227b8cae501767e095ce17f6d448b95fc4a8dc97268f6d",
        "eb6cafb7290e8bd5f2937522d8d804f58f02bafc",
        "56a005855ea17e0b0958f73ec801ae140b0a1679",
    ),
    "4.37.0-rc1": (
        "2e1bbb832870bb81b7131cb70b13aec2cc7ed9f22e2bdbb236b86076ae20382d",
        "0b77e12952ad39077d80d8bd6b66d601f225c321",
        "31ce06eaadf4a200c0e1407c5f10953cf606b8f8",
    ),
    "4.38.0-rc2": (
        "b812fbdacc61221f732a61f451e5a67a334e271a634272d4fca2f537a2e4f84a",
        "f0762daa887268d43a6198ba4c4eed7f8e3ad59b",
        "b7808c32e98265187e4a9da8ff7380cebbf94efc",
    ),
}
EXTRA = {
    HUGHES: ("RunGameZ", "mathdiscoveries/run-game-on-the-integers",
             "6a5ced7edf8e6040d5bdf36c3a82533d00639279"),
    WANG: ("OreTree", "ZackaryLoevseth/prescribed-odd-vertices-lean",
           "f22bd4e2e50ad8d8960b8489687caab82c13e7f5"),
}


def standalone_version(pin):
    lines = pin.read_text(encoding="utf8").splitlines()
    for v, (_, commit, mathlib) in PINS.items():
        if lines[:2] == [f"Lean v{v} {commit}", f"Mathlib {mathlib}"]:
            return v
    raise ValueError(f"Unrecognized standalone compiler or Mathlib pin in {pin}")


def qualification_version(root):
    """Source-only releases carry revision pins inside a checksummed public record."""
    records = list(root.glob("*-PUBLIC-VERIFICATION.json"))
    if len(records) != 1:
        raise ValueError(f"Expected one public verification record in {root}")
    record = records[0]
    raw = record.read_bytes()
    digest = sha256(raw).hexdigest()
    sums = (root / "SHA256SUMS").read_text(encoding="utf-8-sig").splitlines()
    if not any(line.split(maxsplit=1) == [digest, record.name] for line in sums):
        raise ValueError(f"Missing or mismatched checksum for {record}")
    pin = json.loads(raw).get("pin")
    if isinstance(pin, dict):
        for v, (_, compiler, mathlib) in PINS.items():
            if (pin.get("lean"), pin.get("lean_commit"), pin.get("mathlib_commit")) == (v, compiler, mathlib):
                return v
    raise ValueError(f"Unrecognized Lean or Mathlib revision in {record}")


def version(group):
    if group == HUGHES:
        return "4.35.0"
    root = LEAN / group
    if not (root / "lean-toolchain").is_file():
        pin = root / "PIN.txt"
        return standalone_version(pin) if pin.is_file() else qualification_version(root)
    v = (root / "lean-toolchain").read_text().strip().removeprefix("leanprover/lean4:v")
    if group == HALF_CODE:
        if (root / "MATHLIB_PIN.txt").read_text(encoding="utf8").strip() != PINS[v][2]:
            raise ValueError(f"Check the Mathlib pin in {group}")
    elif group != NCI3:
        deps = tomllib.loads((root / "lakefile.toml").read_text())["require"]
        dep, rev = ("OreOddTrees", EXTRA[WANG][2]) if group == WANG else ("mathlib", PINS[v][2])
        if not any(d["name"] == dep and d["rev"] == rev for d in deps):
            raise ValueError(f"Check the dependency pins in {group}")
    return v


def install(work, v):
    digest, commit, _ = PINS[v]
    archive = work / f"lean-{v}-linux.tar.zst"
    url = f"https://github.com/leanprover/lean4/releases/download/v{v}/{archive.name}"
    sp.run(["curl", "-fsSL", "--retry", "4", "-o", archive, url], check=True)
    with archive.open("rb") as stream:
        if file_digest(stream, "sha256").hexdigest() != digest:
            raise ValueError(f"Lean archive mismatch for {v}")
    sp.run(["tar", "--zstd", "-xf", archive, "-C", work], check=True)
    archive.unlink()
    os.environ["PATH"] = str(work / f"lean-{v}-linux/bin") + os.pathsep + os.environ["PATH"]
    if sp.check_output(["lean", "-g"], text=True).strip() != commit:
        raise ValueError("Wrong Lean commit")
    sp.run(["lean", "--version"], check=True)


def checkout(repo, rev, dest):
    print(f"Checking out {repo} at {rev}")
    sp.run(["git", "init", "-q", dest], check=True)
    git = ["git", "-C", dest]
    sp.run([*git, "remote", "add", "origin", f"https://github.com/{repo}.git"], check=True)
    sp.run([*git, "fetch", "-q", "--depth=1", "--no-tags", "origin", rev], check=True)
    sp.run([*git, "checkout", "-q", "--detach", rev], check=True)
    if sp.check_output([*git, "rev-parse", "HEAD"], text=True).strip() != rev:
        raise ValueError(f"Wrong revision of {repo}")


def packages(work, v, roots, copies):
    if not roots:
        return []
    mathlib = work / "mathlib"
    checkout("leanprover-community/mathlib4", PINS[v][2], mathlib)
    if (mathlib / "lean-toolchain").read_text().strip() != f"leanprover/lean4:v{v}":
        raise ValueError("Mathlib expects a different compiler")
    for f in copies:
        rel = Path(*f.parts[f.parts.index("Mathlib"):])
        if f.read_bytes() != (mathlib / rel).read_bytes():
            raise ValueError(f"Upstream source mismatch for {f}")
    sp.run(["lake", "exe", "cache", "get", *sorted(roots)], cwd=mathlib, check=True)
    libs = [mathlib / ".lake/build/lib/lean", *sorted(mathlib.glob(".lake/packages/*/.lake/build/lib/lean"))]
    for module in roots:
        path = Path(*module.split(".")).with_suffix(".olean")
        if not any((lib / path).is_file() for lib in libs):
            raise FileNotFoundError(f"Missing dependency {module}")
    return libs
