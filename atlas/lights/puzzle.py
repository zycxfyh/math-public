"""The Seventh Light. Python 3.11+, standard library, from the repository root.

Recompute the target family from real hyperplane traces. Play uses only the
rectangle rule. No equation table, campaign list or JavaScript is read here.
"""

from __future__ import annotations

import argparse
import json
import re
import sys
from functools import lru_cache
from itertools import combinations, permutations, product
from pathlib import Path
from urllib.parse import urlencode

from ..cover_census import VERTICES, traces

FULL = 65535
BASE = "https://zycxfyh.github.io/math-public/lights"


def bits(s):
    return [i for i in range(16) if s >> i & 1]


def code(s):
    return f"{s:04x}"


def mask(points):
    if (not isinstance(points, (list, tuple)) or len(points) > 4 or
            any(type(i) is not int or not 0 <= i < 16 for i in points) or
            len(set(points)) != len(points)):
        raise ValueError("use up to four different integer lamp labels between 0 and 15")
    return sum(1 << i for i in points)


def corners():
    # Two diagonals have the same midpoint. Coordinates are ordinary integers.
    by_sum = {}
    rules = {}
    for i, j in combinations(range(16), 2):
        key = tuple(x + y for x, y in zip(VERTICES[i], VERTICES[j]))
        for a, b in by_sum.get(key, []):
            group = mask([a, b, i, j])
            for x in (a, b, i, j):
                source = group ^ (1 << x)
                if source in rules:
                    raise ArithmeticError("ambiguous fourth corner")
                rules[source] = 1 << x
        by_sum.setdefault(key, []).append((i, j))
    return rules


RULES = corners()


@lru_cache(maxsize=65536)
def close(s):
    """Compute to a fixed point. Follow-up forced corners count as inputs."""
    while True:
        old = s
        for i, j, k in combinations(bits(old), 3):
            s |= RULES.get((1 << i) | (1 << j) | (1 << k), 0)
        if s == old:
            return s


@lru_cache(maxsize=1)
def catalog():
    """Keep exactly the two-trace targets without a disjoint two-trace cover."""
    patterns = sorted(traces())
    reject = set(patterns)
    possible = {}
    multiple = set()
    for x, y in combinations(patterns, 2):
        target = x | y
        if not x & y:
            reject.add(target)
        elif target in possible:
            multiple.add(target)
        else:
            possible[target] = (x, y)
    if multiple - reject:
        raise ArithmeticError("nonunique pair at a puzzle target")
    return {s: possible[s] for s in sorted(possible.keys() - reject)}


def images(s):
    """The 24 axis orders and the 16 ways to complement coordinates."""
    on = bits(s)
    for axes in permutations(range(4)):
        labels = [sum(((i >> k) & 1) << j for j, k in enumerate(axes)) for i in on]
        for flip in range(16):
            yield sum(1 << (i ^ flip) for i in labels)


@lru_cache(maxsize=1)
def classes():
    remaining = set(catalog())
    orbits = {}
    while remaining:
        s = min(remaining)
        orbit = set(images(s))
        if not orbit <= remaining:
            raise ArithmeticError("overlapping or incomplete symmetry classes")
        orbits[s] = tuple(sorted(orbit))
        remaining -= orbit
    return orbits


def target(value):
    if not isinstance(value, str) or not re.fullmatch(r"[0-9a-fA-F]{4}", value):
        raise ValueError("expected a four-digit hexadecimal board code")
    n = int(value, 16)
    if n not in catalog():
        raise ValueError("this board is outside the puzzle family")
    return n


def starts(goal, other):
    private = bits(goal & ~other)
    return [mask(pts) for k in range(1, 5) for pts in combinations(private, k) if close(mask(pts)) == goal]


@lru_cache(maxsize=4080)
def solutions(s):
    """Pin-free shared lamps, up to interchange of the two colours."""
    x, y = catalog()[s]
    rows = tuple(product(starts(x, y), starts(y, x)))
    if not rows:
        raise ArithmeticError("no solution without a pin on a shared lamp")
    return rows


def checked_state(board, a, b):
    s, p, q = target(board), mask(a), mask(b)
    if (p | q) & ~s or p & q:
        raise ValueError("pin only target lamps, with at most one pin per lamp")
    return s, p, q


def play(board: str, a=(), b=()):
    s, p, q = checked_state(board, a, b)
    x, y = close(p), close(q)
    done = (x | y) == s
    if done and {x, y} != set(catalog()[s]):
        raise ArithmeticError("unexpected rectangle cover")
    pinned = x & y & (p | q)
    return dict(schema="seventh-light/v1", board=code(s), pins=dict(a=bits(p), b=bits(q)),
                lit=dict(a=bits(x), b=bits(y)), shared=bits(x & y), pinnedShared=bits(pinned),
                missing=bits(s & ~(x | y)), spill=bits((x | y) & ~s),
                solved=done, bonus=done and not pinned)


def hint(board: str, a=(), b=()):
    """One reversible edit on a shortest route to a bonus position."""
    s, p, q = checked_state(board, a, b)
    options = solutions(s)
    steps, u, v = min(((p ^ u).bit_count() + (q ^ v).bit_count(), u, v)
                      for pair in options for u, v in (pair, pair[::-1]))
    for op, side, candidates in [("remove", "a", p & ~u), ("remove", "b", q & ~v),
                                 ("add", "a", u & ~p), ("add", "b", v & ~q)]:
        if candidates:
            return dict(edits=steps, operation=op, color=side, lamp=bits(candidates)[0])
    return dict(edits=0, operation="done", color=None, lamp=None)


def links(record):
    args = dict(mask=record["board"], a=code(mask(record["pins"]["a"])), b=code(mask(record["pins"]["b"])))
    return {lang: BASE + suffix + "?" + urlencode(args) + "#board"
            for lang, suffix in (("en", ".html"), ("zh", ".zh.html"))}


def _unique(items):
    if len(dict(items)) != len(items):
        raise ValueError("duplicate JSON key")
    return dict(items)


def verify(receipt: str):
    if not isinstance(receipt, str) or len(receipt.encode("utf8")) > 8192:
        raise ValueError("expected up to 8 KiB of JSON text")
    try:
        row = json.loads(receipt, object_pairs_hook=_unique)
        expected = play(row["board"], row["pins"]["a"], row["pins"]["b"])
        if json.dumps(row, sort_keys=True) != json.dumps(expected, sort_keys=True):
            raise ValueError("position differs from the recomputed record")
    except (KeyError, TypeError, RecursionError) as exc:
        raise ValueError("invalid position") from exc
    return dict(valid=True, solved=expected["solved"], bonus=expected["bonus"], replay=links(expected))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="op", required=True)
    sub.add_parser("list")
    for cmd in ("play", "hint"):
        p = sub.add_parser(cmd)
        p.add_argument("board")
        for side in ("a", "b"):
            p.add_argument("--" + side, type=int, nargs="*", default=[])
    sub.add_parser("verify").add_argument("file", type=Path)
    args = parser.parse_args()
    try:
        if args.op == "list":
            result = [dict(board=code(s), copies=len(orbit), targets=bits(s), bonus=len(solutions(s)))
                      for s, orbit in classes().items()]
        elif args.op == "verify":
            with args.file.open("rb") as src:
                result = verify(src.read(8193).decode("utf8"))
        else:
            result = (play if args.op == "play" else hint)(args.board, args.a, args.b)
        print(json.dumps(result, indent=2))
        return 0
    except (ValueError, OSError) as exc:
        print(json.dumps(dict(valid=False, error=str(exc))), file=sys.stderr)
        return 1


if __name__ == "__main__":
    sys.exit(main())
