"""Decode the checked-in Lean witnesses. No search or new coefficients at build time."""

import json
import re
from base64 import b64encode
from pathlib import Path
from struct import pack

from .data import ROOT

DIRECTORY = Path("lean/p064-exact-cover4")
LEAF = re.compile(r"\(\.leaf (\d+) ⟨([(),\d-]+)⟩\)")
RANGE = re.compile(
    r"def (datarange\d{3}|probeBlock) : List \(List Nat\) := (\[\[.*?\]\])\s+"
    r"theorem \w+ : checkRange actualTable (\d+) \1 = true := by decide",
    re.DOTALL,
)


def intersection(coeff):
    if len(coeff) != 5 or not any(coeff[:4]):
        raise ValueError("Invalid hyperplane")
    return sum(1 << v for v in range(16) if sum(coeff[i] * ((v >> i) & 1) for i in range(4)) == coeff[-1])


def planes(text):
    """CoverCore.lookup consumes the least significant bit at each node."""
    table = {}
    (line,) = [s for s in text.splitlines() if s.startswith("def actualTable : Table := ")]
    tree = line.split(" := ", 1)[1].strip()

    def parse(at, key, bit):
        if tree.startswith("(.node ", at):
            left = parse(at + 7, key, bit * 2)
            right = parse(left + 1, key + bit, bit * 2)
            if tree[left] != " " or tree[right] != ")":
                raise ValueError(f"Malformed plane tree at offset {at}")
            return right + 1
        leaf = LEAF.match(tree, at)
        if not leaf or key in table:
            raise ValueError(f"Expected a unique plane at offset {at}")
        coeff = [int(n.strip("()")) for n in leaf[2].split(",")]
        if intersection(coeff) != int(leaf[1]):
            raise ValueError(f"Plane {key} has an inconsistent vertex mask")
        table[key] = coeff
        return leaf.end()

    if parse(0, 0, 1) != len(tree) or set(table) != set(range(536)):
        raise ValueError("Unexpected witness table shape")
    return [table[k] for k in range(len(table))]


def blocks(directory):
    # Group15 consumes an earlier proof of block 254 from ProbeBlock.lean.
    result = {}
    for name in [*(f"Group{i:02d}" for i in range(16)), "ProbeBlock"]:
        source = (directory / f"{name}.lean").read_text(encoding="utf8")
        for block in RANGE.finditer(source):
            start = int(block[3])
            batch = json.loads(block[2])
            if start in result or start % 256 or len(batch) != 256 or len(block[2].splitlines()) != 256:
                raise ValueError(f"Inconsistent certificate range {start}")
            result[start] = (name, source.count("\n", 0, block.start()) + 1, batch)
    if set(result) != set(range(0, 65536, 256)):
        raise ValueError("Expected 256 disjoint blocks of 256 witnesses")
    return [result[start] for start in sorted(result)]


def certificates(directory=ROOT / DIRECTORY):
    coeffs = planes((directory / "CoverTable.lean").read_text(encoding="utf8"))
    masks = list(map(intersection, coeffs))
    if len(set(masks)) != len(masks):
        raise ValueError("Repeated plane intersections")
    rows, starts = [], []
    first = bytearray()
    for name, line, batch in blocks(directory):
        starts.append([name, line])
        for row in batch:
            target = len(rows)
            if any(type(i) is not int or not 0 <= i < len(masks) for i in row):
                raise ValueError(f"Unknown plane in row {target}")
            if target == 0:
                if row:
                    raise ValueError("Unexpected nonempty witness for the empty set")
            else:
                if not row or len(row) > (4 if target.bit_count() == 15 else 3):
                    raise ValueError(f"Length bound failed for row {target}")
                head = masks[row[0]]
                # Check that following first choices reconstructs this exact row,
                # including order. Only then may we omit the redundant suffix.
                if not head or head & target != head or rows[target ^ head] != row[1:]:
                    raise ValueError(f"Disjoint cover or suffix mismatch for row {target}")
            first.extend(pack("<H", row[0] if row else 0))
            rows.append(row)
    if len(rows) != 65536 or sum(len(row) == 4 for row in rows) != 16:
        raise ValueError("Incomplete four-cube table")
    return {"planes": coeffs, "first": b64encode(first).decode("ascii"), "starts": starts}
