"""Independent verifier and command line interface for the Two Clocks reader.

Python 3.11+ standard library. Reads JSON only, never executes submitted code.
"""

from __future__ import annotations

import argparse
import itertools
import json
import math
import sys
from functools import lru_cache
from pathlib import Path
from urllib.parse import urlencode

MAX = 28
KINDS = ("all", "odd", "even")
RELATIONS = ("A", "B", "tie", "notA", "notB")
BASE = "https://zycxfyh.github.io/math-public/echo"


def bounded(k, stop=MAX):
    if type(k) is not int or not 0 <= k <= stop:
        raise ValueError(f"expected an integer from 0 to {stop}")


@lru_cache(maxsize=2048)
def walk(a: int, k: int, z: int) -> int:
    """Same four choices as TwoClocks.walks, caching positions modulo 21."""
    if k == 0:
        return int(z == 0)
    return sum(walk(a, k-1, (z+d) % 21) for d in (1, -1, a, -a))


def observation(k: int) -> dict:
    bounded(k)
    a, b = walk(6, k, 0), walk(8, k, 0)
    # Count binary tapes with binomial coefficients, not Pascal-row updates.
    q = [0, 0, 0]
    for j in range(k + 1):
        q[(2*j-k) % 3] += math.comb(k, j)
    groups = []
    totals = [0, 0]
    for p in range(-k, k+1, 2):
        if p % 7:
            continue
        copies = math.comb(k, (k+p)//2)
        target = (-p) % 3
        left, right = copies*q[target], copies*q[0]
        groups.append(dict(p=p, copies=str(copies), target=target,
                           left=str(left), right=str(right), gap=str(left-right)))
        totals[0] += left
        totals[1] += right
    if totals != [a, b]:
        raise ArithmeticError("the two calculations disagree")
    return dict(steps=k, words=str(4**k), a=str(a), b=str(b), gap=str(a-b),
                result="A" if a > b else "B" if a < b else "tie",
                q=list(map(str, q)), groups=groups)


def route(p: str, q: str) -> dict:
    if (type(p) is not str or type(q) is not str or len(p) != len(q)
            or len(p) > MAX or set(p+q) - set("+-")):
        raise ValueError("provide two strings of +/- of equal length, at most 28 signs")
    steps = {"++": (1, 1), "--": (-1, -1), "+-": (-6, 8), "-+": (6, -8)}
    a, b, da, db = [0], [0], [], []
    for u, v in zip(p, q, strict=True):
        s, t = steps[u+v]
        da.append(s)
        db.append(t)
        a.append((a[-1]+s) % 21)
        b.append((b[-1]+t) % 21)
    return dict(p=p, q=q, x=p.count("+")-p.count("-"), y=q.count("+")-q.count("-"),
                a=a, b=b, da=da, db=db)


def challenge(start: int, kind: str, relation: str) -> dict:
    """Include the start. A/B mean strictly ahead, notB means A >= B."""
    bounded(start, MAX-1)
    if kind not in KINDS or relation not in RELATIONS:
        raise ValueError("unknown claim")
    # By TwoClocks.comparison these four regions cover all natural numbers.
    # Check their first eligible steps by scanning, independently of engine.js.
    seen, checkpoints, first = set(), [], None
    allowed = {"A": {"A"}, "B": {"B"}, "tie": {"tie"},
               "notB": {"A", "tie"}, "notA": {"B", "tie"}}[relation]
    for k in range(start, MAX+1):
        if kind != "all" and kind != ("odd" if k % 2 else "even"):
            continue
        region = (k % 2, k >= (7 if k % 2 else 14))
        if region not in seen:
            seen.add(region)
            checkpoints.append(k)
        if first is None and observation(k)["result"] not in allowed:
            first = k
    return dict(start=start, kind=kind, relation=relation,
                checkpoints=checkpoints, firstFailure=first)


@lru_cache(maxsize=4)
def _rows(p: int):
    """List the larger bucket in sign order, putting its zigzag last."""
    k = abs(p)
    direction = 1 if p > 0 else -1
    target = -p % 3 if k % 2 else 0
    rows, survivors = [], []
    for steps in itertools.product((direction, -direction), repeat=k):
        if sum(steps) % 3 != target:
            continue
        hit = any(y % 3 == p % 3 for y in itertools.accumulate(steps))
        (rows if hit else survivors).append(steps)
    if len(survivors) != 1:
        raise ArithmeticError("expected one surviving row")
    return rows + survivors


def reflect(p: int, index: int) -> dict:
    if type(p) is not int or abs(p) not in (7, 14):
        raise ValueError("first row sum must be -14, -7, 7 or 14")
    rows = _rows(p)
    if type(index) is not int or not 1 <= index <= len(rows):
        raise ValueError(f"expected a row number from 1 to {len(rows)}")
    steps = rows[index - 1]
    heights = list(itertools.accumulate(steps, initial=0))
    hit = next((i for i, y in enumerate(heights) if y % 3 == p % 3), -1)
    q = "".join("+" if b > 0 else "-" for b in steps)
    other = None
    if hit >= 0:
        paired = [y if i <= hit else 2*heights[hit]-y for i, y in enumerate(heights)]
        other = "".join("+" if b > a else "-" for a, b in itertools.pairwise(paired))
    return dict(k=abs(p), dir=1 if p > 0 else -1, index=index, size=len(rows),
                p=p, q=q, heights=heights, wall=p % 3, hit=hit, other=other)


def links(k: int, claim: dict | None = None, path: dict | None = None, fold: dict | None = None) -> dict:
    args = {"k": k}
    if claim is not None:
        args.update({key: claim[key] for key in ("start", "kind", "relation")})
    if path is not None:
        args.update({key: path[key] for key in ("p", "q")})
    if fold is not None:
        args.update(first=fold["p"], pair=fold["index"])
    fragment = "#challenge" if claim else "#fold" if fold else "#tapes" if path else ""
    return {lang: BASE + suffix + "?" + urlencode(args) + fragment
            for lang, suffix in (("en", ".html"), ("zh", ".zh.html"))}


def answer(start: int, kind: str, relation: str) -> dict:
    claim = challenge(start, kind, relation)
    k = claim["firstFailure"]
    return dict(claim=claim, counterexample=None if k is None else observation(k),
                scope="TwoClocks.comparison", replay=links(claim["checkpoints"][0] if k is None else k, claim))


def unique(pairs: list) -> dict:
    obj = dict(pairs)
    if len(obj) != len(pairs):
        raise ValueError("duplicate JSON key")
    return obj


def verify(text: str) -> dict:
    if not isinstance(text, str) or len(text.encode("utf8")) > 32768:
        raise ValueError("expected at most 32 KiB of JSON")
    try:
        obj = json.loads(text, object_pairs_hook=unique)
        k = obj["observation"]["steps"]
        data = observation(k)
        path = route(obj["path"]["p"], obj["path"]["q"])
        if len(path["p"]) != k:
            raise ValueError("wrong tape length")
        c = obj["claim"]
        claim = challenge(c["start"], c["kind"], c["relation"])
        fold = reflect(obj["fold"]["p"], obj["fold"]["index"])
        f = claim["firstFailure"]
        expected = dict(schema="two-clocks/v1", observation=data, path=path, fold=fold, claim=claim,
                        counterexample=None if f is None else observation(f), scope="TwoClocks.comparison")
        # Compare types too (False and 0 would otherwise compare equal in Python).
        if json.dumps(obj, sort_keys=True) != json.dumps(expected, sort_keys=True):
            raise ValueError("receipt differs from the recomputed result")
    except (KeyError, TypeError, RecursionError, json.JSONDecodeError) as exc:
        raise ValueError("malformed receipt") from exc
    return dict(valid=True, steps=k, firstFailure=f, scope=expected["scope"],
                replay=links(k, claim, path, fold))


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="cmd", required=True)
    sub.add_parser("count").add_argument("k", type=int)
    pair = sub.add_parser("fold")
    pair.add_argument("p", type=int)
    pair.add_argument("index", type=int)
    check = sub.add_parser("claim")
    check.add_argument("start", type=int)
    check.add_argument("kind", choices=KINDS)
    check.add_argument("relation", choices=RELATIONS)
    sub.add_parser("verify").add_argument("receipt", type=Path)
    opts = parser.parse_args()
    try:
        if opts.cmd == "count":
            result = observation(opts.k)
        elif opts.cmd == "fold":
            result = reflect(opts.p, opts.index)
        elif opts.cmd == "claim":
            result = answer(opts.start, opts.kind, opts.relation)
        else:
            with opts.receipt.open("rb") as reader:
                result = verify(reader.read(32769).decode("utf8"))
    except (ValueError, OSError) as exc:
        print(json.dumps(dict(valid=False, error=str(exc))), file=sys.stderr)
        return 1
    print(json.dumps(result, indent=2))
    return 0


if __name__ == "__main__":
    sys.exit(main())
