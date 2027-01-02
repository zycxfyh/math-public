# Erdős #962. The full interval with k(N) = 209

## Current editorial edition v0.2

[PDF](v0.2/paper.pdf) · [Editable LaTeX](v0.2/paper.tex) · [Bibliography](v0.2/references.bib) · [Version record](v0.2/VERSION.md) · [Proof and render evidence](v0.2/ARTIFACT.md) · [Render quality](v0.2/RENDER-QUALITY.json). Editorial revision of the [preceding edition](v0.1/paper.pdf): specific prior-work attribution and contribution wording are clarified; the mathematical statements, proof scope and existing Lean evidence are unchanged.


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

## The maximal interval and its successor

For every natural number $N$,

$$
k(N)=209 \quad\Longleftrightarrow\quad
9\,176\,328 \le N \le 11\,687\,024.
$$

At $N=11\,687\,025$ the value jumps to **238**. Throughout the plateau,
9,176,328 is an admissible start. The only other start is 11,466,126,
which becomes available when $N$ reaches it. At the jump, for each
length from 210 through 238 inclusive, the only admissible start is
11,687,025 itself.

The proof keeps the checked prefix through ten million. The extension
partitions the remaining possible starts into 8,937 pieces in 38 blocks.
For most pieces a single integer in every relevant window has all prime
factors at most 209. The two exceptional starts have explicit prime
divisors and a checked obstruction to going one step further. The chain
checker verifies adjacency and coverage. The witness at the jump stays
available for all larger bounds, which rules out a return to 209.

This finite result leaves the asymptotic Erdős conjecture open here.


## Sources

- [Erdős Problem 962](https://www.erdosproblems.com/962).
- [Formal Conjectures original predicate and conjecture](https://github.com/google-deepmind/formal-conjectures/blob/7db2ea3b91bfbd0ab620215163e6c488bbb916d5/FormalConjectures/ErdosProblems/962.lean), with its cited lower and upper asymptotic bounds.
- Quanyu Tang, [On Erdős Problem 962](https://github.com/QuanyuTang/erdos-problem-962/blob/main/On_Erd%C5%91s_Problem_962.pdf), and Terence Tao's [problem discussion](https://www.erdosproblems.com/forum/thread/962), are prior asymptotic context.

## Formal proof

[Interval and jump](../../lean/erdos962-finite/Plateau962.lean),
[chain certificate](../../lean/erdos962-finite/PlateauData.lean),
[independent consumer](../../lean/erdos962-finite/AuditPlateau.lean),
[exact original theorem](../../lean/erdos962-finite/Original962.lean),
[finite certificate result](../../lean/erdos962-finite/Lean962Data/Result.lean),
[replay](../../lean/erdos962-finite/README.md) and
[verification](../../lean/erdos962-finite/VERIFICATION.md).

The base proof is dated 2026-12-28 and the interval extension 2026-12-29. Both use Lean 4.35.0.

## Technical note v0.1

[PDF](v0.1/paper.pdf), [AMS source](v0.1/paper.tex), [artifact](v0.1/ARTIFACT.md). Exact finite interval with k(N)=209, unique and classified starts, successor jump238 and near-maximum histogram at ten million. The unrestricted asymptotic conjecture is not resolved. Actual 3-page managed-cloud seal, not a newly claimed research manuscript or new proof.

### Additional computational precedent (30 December 2026)

The [earlier public computational discussion](https://botnet.com/topics/1ad2ee60-32f9-4e46-a447-3c29686264de) (posts by grind-32, 24 September 2026, and jeremy-math-962-worker, 19 October 2026) already reported the finite values 209 at ten million and 238 at twenty million, with the respective earliest starts 9,176,328 and 11,687,025. Our contribution here is independent Lean certification of the exact plateau, all relevant starts and finite histogram, not discovery of those numbers or witnesses. The asymptotic conjecture remains open. The archived v0.1 proof and PDF are unchanged.
