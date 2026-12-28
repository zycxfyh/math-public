#set page(paper:"a4",margin:(x:23mm,y:18mm),numbering:"1",header:align(right)[#text(8pt,fill:luma(105))[RESEARCH MANUSCRIPT · 29 DECEMBER 2026]])
#set text(font:"Libertinus Serif",size:10pt,lang:"en")
#set par(justify:true,leading:0.53em)
#set heading(numbering:"1.")
#set math.equation(numbering:"(1)")
#align(center)[#text(21pt,weight:"bold")[Extremal non-lifted Ulam anticodes on five and six symbols]
#v(6pt)
Research manuscript · Version 0.2]
*Abstract.* We determine the maximum size and classify all extremal diameter-two Ulam anticodes on five and six symbols which are not contained in any lifted ball of the prescribed diameter. For five symbols the maximum is 18, with 27 identity-containing families, four symbol-relabeling classes and 180 labeled families. For six symbols the maximum is 24, with 16 identity-containing families, four symbol-relabeling classes and 480 labeled families; each of the four orbits has size 120. The size-18 witness on five symbols was given by Sun, Zhao and Ge. We prove matching upper bounds and full finite classifications using kernel-checked clique certificates and symbolic incidence counting. The six-symbol case requires excluding ordinary radius-one balls as well as cylinders. Both developments are verified in Lean.

*Keywords:* Ulam metric; anticodes; lifted balls; finite extremal classification.

= Introduction

For a permutation word on $[n]$, write $op("LCS")(p,q)$ for the length of a longest common subsequence. The Ulam distance is $d_(U) (p,q)=n-op("LCS")(p,q)$. A family of permutations is an anticode of diameter at most $d$ if its members have mutual distance at most $d$.

Sun, Zhao and Ge @sun, Section 6, ask for the extremal size and classification of anticodes not contained in any lifted ball with $|C|+2r=d$, where $C$ is the set of free symbols and $r$ is the radius on the remaining symbols. Here $d=2$, so precisely two types of lifted ball are allowed: a cylinder fixing the order of $n-2$ specified symbols (two free symbols and radius zero), or an ordinary radius-one ball.

This is not the unrestricted diametric problem. A cylinder already has size $n(n-1)$, namely 20 and 30 in our two cases: choose the positions of two distinct free symbols and then fill the remaining positions in the prescribed order. The earlier work of Devlin and Douhovnikoff @devlin, Section 5, reports direct computations of unrestricted cases supporting their conjecture.

Let $cal(E)_n$ be the family of maximum-size diameter-two anticodes on $[n]$ outside all allowed lifted balls. Relabeling means applying an arbitrary bijection to the symbols throughout a family; in particular reversal or inversion is not included in the equivalence relation.

#block(width:100%,inset:10pt,stroke:0.6pt+luma(100),fill:luma(247))[
*Theorem 1.* The following counts are exact:
#table(columns:(auto,auto,auto,auto,auto),align:(left,right,right,right,right),inset:4pt,table.header([$n$],[Maximum],[Contains identity],[Classes],[Labeled]),[5],[18],[27],[4],[180],[6],[24],[16],[4],[480])
For five symbols the orbit sizes are 20, 120, 20, 20 in the representative order below. For six symbols all four orbits have size 120. These classifications are up to symbol relabeling only.
]
The five-symbol case also has the stronger bound of 18 for all anticodes outside cylinders, without explicitly excluding radius-one balls. The six-symbol result uses both exclusions.

= A common certificate method

Form the simple graph with vertex set $S_n$, joining distinct permutations that share an ordered subsequence of length $n-2$. Its cliques are precisely the anticodes under consideration. Relabeling preserves adjacency and the two allowed types of lifted ball. Any nonempty family can therefore be normalized to contain the identity.

For a fixed Boolean adjacency relation with false diagonal, let $R$ be required vertices and $P$ remaining candidates. A state represents all cliques $F$ satisfying $R subset.eq F subset.eq R union P$. At the normalized root $R={op("id")}$, $P=N(op("id"))$. A certificate of bound $b$ and specified cover sets proves that every clique represented by the state either has size at most $b$ or is contained in one cover set.

Three rules suffice:
- *Cover.* Verify $R union P$ is contained in a listed set.
- *Color.* Cover $P$ by independent sets whose number, plus $|R|$, is at most $b$. A clique meets each independent subset at most once.
- *Branch.* For $v in P$, use the include state $(R union {v}, P inter N(v))$ and exclude state $(R,P without {v})$. Every clique satisfies one of the two assumptions.

Induction on this tree proves the result. In implementation the state and color sets may be lists, whose lengths upper-bound their cardinalities, so repetitions cannot produce a spuriously smaller upper bound. Both developments verify the mathematical semantics of their adjacency tests and check all certificate conditions using ordinary Lean kernel computation.

A radius-one ball has size $(n-1)^2+1$. A word at distance one from identity can be obtained by moving a single symbol to a new position; of the $n(n-1)$ possible moves, the $n-1$ adjacent transpositions are counted twice and all others once. The identity adds one. Relabeling gives the same size at every center. Hence the ball has size 17 for $n=5$, and 26 for $n=6$.

= Five symbols

There are 120 permutations. All exact adjacency entries are checked against the common-triple relation. A root certificate with bound 18 and the ten normalized cylinders gives 6, 837 nodes: 3, 418 branches, 3, 258 independent-set leaves, and 161 cylinder leaves. Its conclusion is that a diameter-two anticode is either of size at most 18 or contained in a cylinder.

The matching size-18 family was already given in @sun, Example 2. On five symbols named $a,b,c,x,y$, take the words with $x$ before $y$ and at least two of $a,b,c$ before $x$. Two such words share a subsequence $z x y$ for some common preceding symbol $z$. There are six words with all three symbols before $x$ and twelve with precisely two. Only the pair $x y$ has a fixed relative order throughout the family, so there is no common triple. Its size also exceeds that of a radius-one ball. Thus it lies outside both lifted-ball types.

To classify extremizers, add one universal dummy vertex to the graph and to every listed cover. A size-18 normalized clique becomes a size-19 clique. A second bound-18 certificate uses the ten cylinders and 27 proposed size-18 rows, and has 1, 431 nodes: 715 branches, 483 color leaves and 233 cover leaves. Its soundness forces every normalized size-18 noncylinder clique into a listed row. Inclusion becomes equality because both sets have size 18. Exact row checks establish validity, distinctness and both exclusions.

= Six symbols

The graph now has 720 permutations. Exact root membership is checked for every permutation, and adjacency on the normalized root domain of 207 vertices (identity and its 206 neighbors) is verified against the common-four-subsequence predicate. This suffices: vertices outside the root domain cannot belong to a clique containing identity.

A different cover certificate uses bound 23 directly. It lists 57 cover sets:
- the 15 cylinders fixing four symbols in their identity order;
- the 26 ordinary radius-one balls whose center is within distance one of identity;
- 16 proposed extremal rows, each of size 24.

Every candidate clique containing identity and lying in one of the allowed lifted balls belongs to a ball of one of these normalized types. The exact cover checks prove that each designated cylinder or ball set lies in the corresponding mathematically defined set. The 16 other rows are validated individually as anticodes with both exclusions; each contains identity.

The certificate has 9, 185 prefix-tree nodes: 4, 592 branches, 1, 862 independent-set leaves and 2, 731 cover leaves. It is partitioned into 44 Lean shards (228 checked inter-shard join declarations in the final proof); all branch-state updates are validated. The soundness theorem is generalized to the supplied bound rather than adding a dummy.

A normalized anticode outside all lifted balls with at least 24 elements cannot have a color-bound leaf, nor be covered by any of the 15 cylinders or 26 balls. It must be contained in one of the 16 rows. Because each row has exactly 24 distinct elements, its size is 24 and it equals that row. This proves the upper bound and catalogue exhaustiveness together. Any row witnesses attainment.

This differs essentially from the five-symbol bound: a radius-one ball on six symbols has size 26, greater than 24. Such a ball is not contained in a cylinder: for every pair of symbols, moving one across the other reverses its relative order in a word of the ball. Dropping the radius-one-ball exclusion would therefore make the claimed six-symbol bound false.

= Four classes at each size

Use zero-based positions and define the invariant
$ s_(F) (x)=sum_(p in F) op("pos")_(p) (x), quad S(F)={s_(F) (x):x in [n]}. $
Symbol relabeling permutes the arguments of $s_F$, hence preserves the set $S(F)$. Within each of the two normalized catalogues, exact relabeling witnesses map every row to one of four representatives. The following invariant values for the four representatives distinguish them.

#table(columns:(auto,auto,1fr,auto,auto),align:(left,left,left,right,right),inset:4pt,table.header([$n$],[Class],[$S(F)$],[Rooted],[Labeled]),[5],[A],[6, 30, 48],[3],[20],[5],[B],[7, 34, 36, 38, 65],[18],[120],[5],[C],[6, 36, 66],[3],[20],[5],[D],[24, 42, 66],[3],[20],[6],[A],[36, 54, 84, 114],[4],[120],[6],[B],[6, 36, 66, 84],[4],[120],[6],[C],[6, 36, 68, 114],[4],[120],[6],[D],[6, 52, 84, 114],[4],[120])

For explicit reproducibility, the following lists specify the representatives by zero-based lexicographic ranks of ordinary words on $[n]$; rank zero is the identity. The rank convention and word-to-position conversion were checked against the actual finite data.

#text(weight:"bold")[Five symbols.]
#text(size:9pt)[
A: 0, 1, 2, 3, 4, 5, 6, 7, 12, 13, 18, 19, 48, 49, 72, 73, 96, 97.

B: 0, 1, 2, 3, 4, 6, 7, 8, 9, 12, 13, 14, 24, 48, 50, 60, 72, 74.

C: 0, 1, 2, 3, 6, 7, 8, 9, 12, 13, 14, 15, 24, 26, 48, 50, 72, 74.

D: 0, 1, 2, 12, 14, 15, 24, 25, 26, 36, 38, 39, 72, 74, 75, 78, 80, 81.
]

#text(weight:"bold")[Six symbols.]
#text(size:9pt)[
A: 0, 1, 2, 12, 72, 78, 80, 81, 120, 121, 122, 132, 192, 198, 200, 201, 480, 486, 488, 489, 504, 510, 512, 513.

B: 0, 1, 2, 3, 4, 5, 6, 7, 12, 13, 18, 19, 48, 49, 72, 73, 96, 97, 360, 361, 480, 481, 600, 601.

C: 0, 1, 2, 3, 6, 7, 8, 9, 12, 13, 14, 15, 24, 26, 48, 50, 72, 74, 240, 242, 360, 362, 480, 482.

D: 0, 1, 2, 12, 14, 15, 24, 25, 26, 36, 38, 39, 72, 74, 75, 78, 80, 81, 122, 132, 242, 252, 480, 486.
]

All catalogue rows meet the relevant original LCS condition. The four representatives for each size are pairwise inequivalent by $S(F)$, which is a set rather than a multiset. Surjectivity of the explicit orbit cover proves there are no additional classes.

= Counting labeled extremizers

For fixed $p in S_n$, relabeling by its position map sends it to identity and gives a bijection between extremizers containing $p$ and those containing identity. Let $M_n$ be the extremizer size and $r_n$ the number of normalized extremizers. Double count pairs $(F,p)$ with $F in cal(E)_n$, $p in F$:
$ M_n |cal(E)_n| = n! r_n. $
Thus $120 dot 27/18=180$ for five symbols and $720 dot 16/24=480$ for six symbols.

The bijection preserves each relabeling class. The normalized counts are $(3, 18, 3, 3)$ at size five and $(4, 4, 4, 4)$ at size six; the classwise incidence formula gives the individual orbit sizes stated above. These equalities count finite sets of native permutations, without enumerating the whole power set.

= Formal proof and reproducibility

Both developments use native finite sets of permutations, and exact equivalences between the finite encodings and the mathematical common-subsequence predicates. At size six this employs common quadruples for graph adjacency and common quintuples for ordinary balls. The finite encodings, checked certificate soundness, row properties, relabel maps and incidence identities are all part of the formal proof.

The five-symbol closure contains 77 verified Lean modules (56 upper/existence and 21 classification). The six-symbol closure contains 105 modules, reusing two already verified five-symbol core modules and adding 103. All use Lean 4.38.0-rc2 and Mathlib b7808c32e98265187e4a9da8ff7380cebbf94efc. The five-symbol independent imports report 20 and 26 standard-only axiom checks; the six-symbol imports report 13, with four checked rejecting controls. Both source closures have exact frozen digests and replay instructions in the artifact metadata.

Main declarations in both namespaces `UlamFive` and `UlamSix` include:
- `original_nonlifted_upper`, `original_nonlifted_maximum`;
- `original_catalogue_complete`, `native_row_valid`;
- `original_four_exact_orbits`, `original_global_extremizer_count`.
The individual orbit sizes are proved by `UlamFive.original_all_orbit_sizes` and `UlamSix.original_every_orbit_card`.

The general problem posed in Section 6 of @sun, and its separate unrestricted conjecture, are not resolved by these finite results.

#bibliography("references.bib",style:"ieee",title:"References")
