"""Exact crossing certificates for integer exponents p >= 3.

The Lean statements also cover nonintegral real exponents. This program
only uses integer arithmetic. A three-bin min-plus calculation checks
the formula independently on request.
"""
import argparse
import json


def cost(m, p, x):
    return (x * (m - x)) ** p


def rounded(m, p, a):
    d, e = divmod(a, 3)
    return (3 - e) * cost(m, p, d) + e * cost(m, p, d + 1)


def profile(m, p, a):
    b = min(a, 3 * m - a)
    if b <= m:
        return min(cost(m, p, b), rounded(m, p, b))
    r = b - m
    return cost(m, p, r // 2) + cost(m, p, (r + 1) // 2)


def certificate(m, p):
    if not (type(m) is int and type(p) is int and m >= 2 and p >= 3):
        raise ValueError("expected integers m >= 2 and p >= 3")
    lo, hi = m // 2, m
    steps = 0
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if rounded(m, p, mid) <= cost(m, p, mid):
            lo = mid
        else:
            hi = mid
        steps += 1
    j = lo
    left, right = rounded(m, p, j), cost(m, p, hi)
    if not (m // 2 <= j < m and hi == j + 1 and
            left <= cost(m, p, j) and right <= rounded(m, p, hi)):
        raise ArithmeticError("invalid crossing certificate")
    center = m + m // 2
    middle = cost(m, p, m // 4) + cost(m, p, (m // 2 + 1) // 2)
    peak = max(left, right, middle)
    seats = [(j, left), (hi, right), (center, middle)]
    witnesses = [a for a, v in seats if v == peak]
    return dict(m=m, p=p, j=j, bisections=steps, left=left, right=right,
                center=middle, maximum=peak, candidate_witnesses=witnesses)


def check(m, p):
    # Three independent quota choices. Repeated min-plus convolution
    # considers every triple, without sorting, thresholding or rounding.
    terms = [(x * (m - x)) ** p for x in range(m + 1)]
    best = [0]
    for _ in range(3):
        scores = [3 * max(terms) + 1] * (len(best) + m)
        for i, u in enumerate(best):
            for k, v in enumerate(terms):
                if u + v < scores[i + k]:
                    scores[i + k] = u + v
        best = scores
    record = certificate(m, p)
    if (best != [profile(m, p, a) for a in range(3 * m + 1)] or
            record["maximum"] != max(best) or
            not record["candidate_witnesses"] or
            any(best[a] != record["maximum"] for a in record["candidate_witnesses"])):
        raise ArithmeticError(record)
    return record


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("m", type=int, help="vertices per part, at least 2")
    parser.add_argument("p", type=int, help="integer exponent, at least 3")
    parser.add_argument("--check", action="store_true",
                        help="compare all shore sizes with quadratic dynamic programming")
    args = parser.parse_args()
    if args.m < 2 or args.p < 3:
        parser.error("expected m >= 2 and p >= 3")
    solve = check if args.check else certificate
    print(json.dumps(solve(args.m, args.p), indent=2))


if __name__ == "__main__":
    main()
