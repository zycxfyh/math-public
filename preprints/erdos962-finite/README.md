# Erdős #962 at N=10^7

For each natural N, let k(N) be the greatest k<=N such that there is
a natural starting value m<=N and every integer m+1 through m+k
has a prime divisor strictly greater than k.

At N=10,000,000 the maximum is exactly 209. The unique maximizing
start is 9,176,328, and no larger k is admissible. The numbers of
admissible starting values, respectively for k=190,...,210, are

```
157,114,107,65,61,57,53,13,12,11,10,9,8,7,6,5,4,3,2,1,0
```

The finite certificate uses the prime-factor criterion, complete
finite gap checks, and checked projection summaries. The terminal
Lean theorem transfers the maximum, uniqueness and histogram to the
original predicate.

This finite result does not prove the asymptotic Erdős conjecture.

## Sources

- [Erdős Problem 962](https://www.erdosproblems.com/962).
- [Formal Conjectures original predicate and conjecture](https://github.com/google-deepmind/formal-conjectures/blob/7db2ea3b91bfbd0ab620215163e6c488bbb916d5/FormalConjectures/ErdosProblems/962.lean), with its cited lower and upper asymptotic bounds.
- Quanyu Tang, [On Erdős Problem 962](https://github.com/QuanyuTang/erdos-problem-962/blob/main/On_Erd%C5%91s_Problem_962.pdf), and Terence Tao's [problem discussion](https://www.erdosproblems.com/forum/thread/962), are prior asymptotic context.

## Formal proof

[Exact original theorem](../../lean/erdos962-finite/Original962.lean),
[finite certificate result](../../lean/erdos962-finite/Lean962Data/Result.lean),
[replay](../../lean/erdos962-finite/README.md) and
[verification](../../lean/erdos962-finite/VERIFICATION.md).

Source version: 2026-12-28, Lean 4.35.0.
