# Exact hyperplane covers of the real four-cube

Let S be a subset of the sixteen vertices of the real Boolean
four-dimensional cube. An exact cover is a finite collection of
affine hyperplanes, each with nonzero normal vector, whose union
meets the cube in exactly S.

## Theorem

The largest necessary exact-cover size is four. Precisely the sixteen
targets formed by removing a single vertex from the full cube require
four hyperplanes. All remaining 65,520 targets admit at most three.

For the upper bound, 536 distinct candidate integer-plane intersection
patterns, with normals in [-3,3]^4, provide constructive certificates
for every possible target. A recurrence removes disjoint contained
patterns including the least uncovered bit. The finite proof checks
each plane and every exact union, then identifies the indexed bitmask
space with actual subsets of the real cube. The integer witnesses map
to genuine affine real hyperplanes.

The lower bound handles arbitrary real coefficients: the product of
at most three affine forms has zero fourfold alternating difference
on the Boolean cube. If the factors cover every vertex except one,
the product would be nonzero at precisely that vertex, contradicting
the vanishing difference.

The finite upper certificates need not enumerate every possible
intersection pattern of real hyperplanes. They do not establish a
complete minimum-count histogram for overlapping covers. The result
does not resolve the asymptotic leading constant in Problem 5.

## Sources and prior work

Tom Johnston, [Exact hyperplane covers using O(2^n/n^2) hyperplanes](https://arxiv.org/html/2612.40891v1)
(24 December 2026), defines the exact-cover number and establishes
its asymptotic order. Problem 5 concerns the exact asymptotic
leading constant.

Noga Alon and Zoltan Furedi, *Covering the cube by affine hyperplanes*,
European J. Combin. 14 (1993), 79-83, established the missing-singleton
lower bound for general n. James Aaronson, Carla Groenland, Andrzej
Grzesik, Tom Johnston and Bartlomiej Kielak,
[Exact hyperplane covers for subsets of the hypercube](https://arxiv.org/abs/2010.00315v4)
(Discrete Math. 344, 2021, 112490), treat up to four missing vertices
and give asymptotic bounds; these are prior overlapping cases.
The finite classification here is expressed as an all-target
native real theorem.

## Formal proof

[Original semantics and extremizers](../../lean/p064-exact-cover4/OriginalCover4.lean),
[real lower bound](../../lean/p064-exact-cover4/RealLower.lean),
[replay](../../lean/p064-exact-cover4/README.md), and
[native verification](../../lean/p064-exact-cover4/VERIFICATION.md)
(Lean 4.38.0-rc2, source version 2026-12-28).

## Technical preprint

[Version 0.1, 29 December 2026](v0.1/VERSION.md) -- [four-page AMS PDF](v0.1/paper.pdf), [LaTeX](v0.1/paper.tex), [alternate Typst](v0.1/paper.typ), [references](v0.1/references.bib). Exact classification of the real four-cube extremizers; the general asymptotic Problem 5 remains open.
