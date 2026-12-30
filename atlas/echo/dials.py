"""Clock detective. An independent, exact checker for one or two fixed questions.

Use odd n from 9 to 51, two distinct unsigned jumps up to (n-1)/2,
and ordered walks from 0 with repeats allowed. Requires only Python 3.11+.
"""

from __future__ import annotations

import argparse
import json
import sys
from functools import lru_cache
from itertools import combinations
from math import comb, gcd
from pathlib import Path
from urllib.parse import urlencode

if __package__:
    from .check import unique
else:
    from check import unique


SIZES = range(9, 52, 2)
LIMIT = 28
BASE = "https://zycxfyh.github.io/math-public/detective"


def _size(n):
    if type(n) is not int or n not in SIZES:
        raise ValueError("expected an odd size in 9..51")


def _questions(ks):
    if not 1 <= len(ks) <= 2 or any(type(k) is not int or not 1 <= k <= LIMIT for k in ks):
        raise ValueError("expected one or two lengths in 1..28")
    if len(ks) != len(set(ks)):
        raise ValueError("choose distinct lengths")
    return sorted(ks)


def scale(n, pair, u):
    """x ↦ u*x mod n carries a whole edge orbit to its image."""
    return tuple(sorted(min(a*u % n, -a*u % n) for a in pair))


@lru_cache(maxsize=len(SIZES))
def _family(n):
    # Sweep the set of raw pairs by removing complete multiplier orbits.
    remaining = set(combinations(range(1, n//2+1), 2))
    units = [u for u in range(1, n) if gcd(n, u) == 1]
    result = []
    while remaining:
        rep = min(remaining)
        orbit = {scale(n, rep, u) for u in units}
        if not orbit <= remaining:
            raise ArithmeticError("inconsistent relabelling")
        remaining -= orbit
        result.append((rep, tuple(sorted(orbit))))
    return tuple(result)


def family(n):
    _size(n)
    return _family(n)


@lru_cache(maxsize=10000)
def returns(n, pair, k):
    """For signs r,s, encode a jump as ((a+b)*r + (a-b)*s) / 2.
    Sum multiplicities of the two independent sign rows, not graph powers.
    """
    a, b = pair
    rows = [(2*i-k, comb(k, i)) for i in range(k+1)]
    return sum(x*y for p, x in rows for q, y in rows
               if ((a+b)*p + (a-b)*q) % (2*n) == 0)


def _reads(n, ks):
    return [(rep, len(orbit), tuple(returns(n, rep, k) for k in ks))
            for rep, orbit in family(n)]


def _clash(n, ks):
    seen = {}
    for rep, _, values in _reads(n, ks):
        if values in seen:
            return seen[values], rep
        seen[values] = rep
    return None


def probe(n: int, *steps: int) -> dict:
    """A failed test includes a pair with equal answers and a separating length."""
    ks = _questions(steps)
    rows = _reads(n, ks)
    clash = _clash(n, ks)
    witness = None
    if clash:
        p, q = clash
        t = next(k for k in range(1, LIMIT+1) if returns(n, p, k) != returns(n, q, k))
        witness = dict(left=list(p), right=list(q), same=[str(returns(n, p, k)) for k in ks],
                       splitAt=t, splitCounts=[str(returns(n, r, t)) for r in clash])
    return dict(schema="clock-detective/v1", n=n, steps=ks, pairs=comb(n//2, 2), classes=len(rows),
                groups=len({values for _, _, values in rows}),
                readings=[dict(jumps=list(rep), copies=c, counts=list(map(str, values)))
                          for rep, c, values in rows], witness=witness)


def candidates(budget):
    """Sort first by largest length, then number of questions, then first length."""
    if type(budget) is not int or budget not in (1, 2):
        raise ValueError("ask at most one or two questions")
    for high in range(1, LIMIT+1):
        yield (high,)
        if budget == 2:
            for low in range(1, high):
                yield (low, high)


def plan(n: int, budget: int) -> dict:
    """Minimize the largest length. Independently recheck every earlier candidate."""
    rejected = []
    for ks in candidates(budget):
        clash = _clash(n, ks)
        if clash is None:
            return dict(n=n, budget=budget, objective="minimum maximum length",
                        steps=list(ks), classes=len(family(n)), rejected=len(rejected),
                        lastFailure=probe(n, *rejected[-1]) if rejected else None,
                        replay=links(n, ks))
        rejected.append(ks)
    raise ArithmeticError("no separating schedule in the supported range")


def links(n, steps):
    ks = _questions(steps)
    _size(n)
    args = dict(n=n, k=ks[0])
    if len(ks) == 2:
        args["l"] = ks[1]
    return {lang: BASE + suffix + "?" + urlencode(args)
            for lang, suffix in (("en", ".html"), ("zh", ".zh.html"))}


def sweep(*steps: int) -> dict:
    """Ask the same question(s) separately at every known size."""
    ks = _questions(steps)
    scores = []
    for n in SIZES:
        row = probe(n, *ks)
        scores.append(dict(n=n, groups=row["groups"], classes=row["classes"]))
    return dict(schema="clock-sweep/v1", steps=ks, tested=len(scores), solved=sum(s["groups"] == s["classes"] for s in scores),
                scores=scores)


def horizon(limit: int) -> dict:
    """A counterexample to every test list bounded by limit. UI range 0..126."""
    if type(limit) is not int or not 0 <= limit <= 126:
        raise ValueError("expected a nonnegative horizon up to 126")
    m = max(7, 6*((limit+5)//6)+1)
    a, b = (1, m-1), (1, m+1)
    u, v = ([returns(3*m, pair, k) for k in range(m+1)] for pair in (a, b))
    if u[:-1] != v[:-1] or u[m]-v[m] != 2:
        raise ArithmeticError("failed to reproduce the first difference")
    return dict(schema="clock-horizon/v1", limit=limit, n=3*m, jumps=[list(a), list(b)],
                tiedCounts=list(map(str, u[:-1])), splitAt=m, splitCounts=[str(u[-1]), str(v[-1])],
                scope="ClockHorizon.different_clocks")


def replay(panel, *, steps=(17,), limit=None):
    """Link to exactly the questions or the first difference of a counterexample."""
    ks = _questions(steps)
    args = dict(k=ks[0])
    if len(ks) == 2:
        args["l"] = ks[1]
    if panel == "horizon":
        example = horizon(limit)
        args.update(limit=limit, at=example["splitAt"])
    elif panel != "sweep":
        raise ValueError("unknown panel")
    return {lang: BASE.removesuffix("detective") + "beyond" + suffix + "?" + urlencode(args) + "#" + panel
            for lang, suffix in (("en", ".html"), ("zh", ".zh.html"))}


def horizon_command(limit):
    return f"python -B atlas/echo/dials.py horizon {limit}"


def verify(text: str) -> dict:
    if not isinstance(text, str) or len(text.encode("utf8")) > 32768:
        raise ValueError("expected at most 32 KiB of JSON")
    try:
        obj = json.loads(text, object_pairs_hook=unique)
        if obj["schema"] == "clock-sweep/v1":
            ks = obj["steps"]
            if not isinstance(ks, list):
                raise ValueError("expected a list of lengths")
            expected = sweep(*ks)
            if json.dumps(obj, sort_keys=True) != json.dumps(expected, sort_keys=True):
                raise ValueError("record differs from the recomputed result")
            return dict(valid=True, tested=expected["tested"], solved=expected["solved"],
                        replay=replay("sweep", steps=ks))
        if obj["schema"] == "clock-horizon/v1":
            expected = horizon(obj["limit"])
            if json.dumps(obj, sort_keys=True) != json.dumps(expected, sort_keys=True):
                raise ValueError("record differs from the recomputed result")
            return dict(valid=True, limit=expected["limit"], splitAt=expected["splitAt"],
                        command=horizon_command(expected["limit"]),
                        replay=replay("horizon", limit=expected["limit"]))
        n, ks = obj["n"], obj["steps"]
        if not isinstance(ks, list):
            raise ValueError("expected a list of lengths")
        expected = probe(n, *ks)
        if json.dumps(obj, sort_keys=True) != json.dumps(expected, sort_keys=True):
            raise ValueError("record differs from the recomputed result")
    except (KeyError, TypeError, RecursionError, json.JSONDecodeError) as exc:
        raise ValueError("malformed record") from exc
    return dict(valid=True, separates=expected["witness"] is None, n=n, steps=ks,
                groups=expected["groups"], classes=expected["classes"], replay=links(n, ks))


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="cmd", required=True)
    test = sub.add_parser("probe")
    test.add_argument("n", type=int)
    test.add_argument("steps", type=int, nargs="+")
    solve = sub.add_parser("plan")
    solve.add_argument("n", type=int)
    solve.add_argument("budget", type=int)
    sub.add_parser("sweep").add_argument("steps", type=int, nargs="+")
    sub.add_parser("horizon").add_argument("limit", type=int)
    sub.add_parser("verify").add_argument("record", type=Path)
    opts = parser.parse_args()
    try:
        if opts.cmd == "probe":
            result = probe(opts.n, *opts.steps)
        elif opts.cmd == "plan":
            result = plan(opts.n, opts.budget)
        elif opts.cmd == "sweep":
            result = sweep(*opts.steps)
        elif opts.cmd == "horizon":
            result = horizon(opts.limit)
        else:
            with opts.record.open("rb") as reader:
                result = verify(reader.read(32769).decode("utf8"))
    except (ValueError, OSError) as exc:
        print(json.dumps(dict(valid=False, error=str(exc))), file=sys.stderr)
        return 1
    print(json.dumps(result, indent=2))
    return 0


if __name__ == "__main__":
    sys.exit(main())
