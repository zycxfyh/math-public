#set page(paper:"a4",margin:(x:23mm,y:18mm),numbering:"1",header:align(right)[#text(8pt,fill:luma(105))[RESEARCH MANUSCRIPT · 28 DECEMBER 2026]])
#set text(font:"Libertinus Serif",size:10pt,lang:"en")
#set par(justify:true,leading:0.53em)
#set heading(numbering:"1.")
#set math.equation(numbering:"(1)")
#align(center)[#text(21pt,weight:"bold")[Extremal non-lifted Ulam anticodes on five symbols]
#v(6pt)
Research manuscript · Version 0.1]
*Abstract.* We determine the largest diameter-two Ulam anticodes on five symbols not contained in a lifted ball of the prescribed diameter. Their maximum size is 18 and there are exactly four classes under relabeling of the symbols. The 27 extremizers containing the identity give 180 labeled families, with orbit sizes 20, 120, 20 and 20. Sun, Zhao and Ge had already exhibited a family of size 18. We prove the matching upper bound and complete finite classification by a checked clique-search certificate, an invariant distinguishing four representatives, and an incidence argument. The proof is verified in Lean with native permutation semantics.

*Keywords:* Ulam metric; anticodes; lifted balls; finite extremal classification.

= Introduction
For a word containing every symbol of $[n]$ exactly once, let $op("LCS")(p,q)$ be the length of a longest common subsequence. The Ulam distance is $d_(U) (p,q)=n-op("LCS")(p,q)$. An anticode of diameter at most $d$ is a set whose members have mutual distance at most $d$.

Sun, Zhao and Ge @sun, Section 6, ask for sharp bounds and a characterization of the extremizers among anticodes not contained in a lifted ball with $|C|+2r=d$. For $n=5,d=2$ an example of size 18 is exhibited in their Example 2. The unrestricted problem is different: a two-free-symbol cylinder already has 20 elements; Devlin and Douhovnikoff @devlin, Section 5, report direct computations of unrestricted cases supporting their conjecture.

In the case $n=5,d=2$, the allowed lifted balls are of two forms: a cylinder, whose permutations have a fixed order on three specified symbols; or an ordinary ball of radius one. A family outside these means not a subset of any such ball. Let $cal(E)$ denote the family of all size-18 anticodes outside both kinds. Relabeling is an arbitrary permutation of the symbols, with no reversal or inversion included in the equivalence relation.

#block(width:100%,inset:10pt,stroke:0.6pt+luma(100),fill:luma(247))[
*Theorem 1.* Every diameter-two anticode on five symbols not contained in any cylinder has at most 18 elements. Among families outside all lifted balls, the bound is attained. There are exactly 27 distinct extremizers containing the identity, exactly four relabeling classes, and exactly 180 labeled extremizers. In the order of the representatives given below, the four orbit sizes are 20, 120, 20 and 20.
]

= The finite graph and the upper certificate

Use the set $S_5$ of 120 permutations as vertices of a simple graph, joining distinct $p,q$ if they have a common triple in the same order. By definition of LCS this is precisely the diameter-two compatibility relation. Anticodes are cliques. Relabeling is a graph automorphism preserving cylinders and balls; any nonempty anticode may be relabeled so that it contains the identity.

After normalization to the identity, the possible cylinders containing it are exactly the ten triples of symbols in their increasing identity order. Write $R$ for vertices required to be in a clique, and $P$ for remaining candidates. The root has $R={op("id")}$ and $P=N(op("id"))$. The certificate proves that every clique $F$ with $R subset.eq F subset.eq R union P$ either has size at most 18 or lies in one of the ten cylinders.

There are three certificate rules.

- *Cover leaf.* The union $R union P$ is checked to lie in one specified cylinder. Every compatible clique is then covered.
- *Color leaf.* A list of independent sets covers $P$, and the number of these sets plus $|R|$ is at most 18. A clique meets each independent set at most once, so has size at most 18.
- *Branch.* For $v in P$, solve the two child states $(R union {v}, P inter N(v))$ and $(R,P without {v})$. Every compatible clique falls in one child according as it contains $v$ or not.

The rule induction proves soundness for an arbitrary finite Boolean adjacency relation with false diagonal. The implementation permits lists rather than sets in the certificate, using their lengths as upper bounds on cardinalities. Thus repeated list entries cannot falsely improve the color bound.

The exact adjacency relation on the 120 permutations is checked against the mathematical common-triple relation. The actual root certificate has 6,837 nodes:
#table(columns:(1fr,1fr),align:(left,right),inset:5pt,table.header([Rule],[Nodes]),[Branches],[3,418],[Independent-set leaves],[3,258],[Cylinder leaves],[161])
Lean verifies this tree by ordinary kernel computation under the soundness theorem, establishing the first bound.

The size-18 example in @sun has $x$ before $y$ and at least two among three other symbols before $x$. Two members share one such symbol $z$ and consequently the subsequence $z x y$. There are six choices with all three other symbols before $x$, and twelve with exactly two; the only pair held in fixed order throughout is $x y$, ruling out a common triple. A radius-one ball has 17 elements: from the identity, a single symbol can be moved to a different position in 20 ways, four adjacent swaps are counted twice, and the identity contributes one. Hence the known example lies outside both allowed lifted balls and the new upper bound is attained.

= Exhaustive extremizer classification

For classification, augment the graph by one new universal vertex $star$. Each original size-18 clique becomes a size-19 clique by inserting $star$. A modified root certificate starts with both $star$ and the identity required. Its cover catalogue consists of the ten cylinders and 27 candidate size-18 rows, each enlarged by $star$.

The same bound-18 checker now proves that every original normalized noncylinder clique of size 18 equals one of these rows: the augmented size is 19, so a color limit of 18 is impossible, and a cylinder leaf is excluded by assumption. A row leaf gives inclusion, hence equality by equal cardinality. The 1,431-node certificate consists of 715 branches, 483 color leaves and 233 cover leaves. No change in the soundness theorem is needed.

All rows have 18 distinct permutations, pairwise compatible triples, no common ordered triple, and contain the identity. They are pairwise distinct. Ordinary radius-one balls have 17 elements, so none of the rows lies in a radius-one ball. Thus the cover argument proves completeness and the row checks prove validity.

== Four representatives

Write a permutation as a word on the symbols 1 through 5, and use zero-based positions when defining
$ s_(F) (x) = sum_(p in F) op("pos")_(p) (x), quad S(F)={s_(F) (x):x in [5]}. $
Symbol relabeling only permutes the arguments of $s_F$, so the set $S(F)$ is an invariant. The representatives below are catalogue rows 0, 1, 4 and 7 respectively (zero-based), converted from the proof's position arrays to word order.

#block(breakable:true)[
*Representative A:*#text(size:9pt)[12345, 12354, 12435, 12453, 12534, 12543, 13245, 13254, 14235, 14253, 15234, 15243, 31245, 31254, 41235, 41253, 51234, 51243.]
#v(4pt)
*Representative B:*#text(size:9pt)[12345, 12354, 12435, 12453, 12534, 13245, 13254, 13425, 13452, 14235, 14253, 14325, 21345, 31245, 31425, 34125, 41235, 41325.]
#v(4pt)
*Representative C:*#text(size:9pt)[12345, 12354, 12435, 12453, 13245, 13254, 13425, 13452, 14235, 14253, 14325, 14352, 21345, 21435, 31245, 31425, 41235, 41325.]
#v(4pt)
*Representative D:*#text(size:9pt)[12345, 12354, 12435, 14235, 14325, 14352, 21345, 21354, 21435, 24135, 24315, 24351, 41235, 41325, 41352, 42135, 42315, 42351.]
]

Every one of the 27 rows is explicitly related by a symbol permutation to one of these. The computed invariant sets differ:
#table(columns:(auto,1fr,auto,auto),align:(left,left,right,right),inset:5pt,table.header([Class],[$S(F)$],[Normalized],[Labeled]),[A],[6, 30, 48],[3],[20],[B],[7, 34, 36, 38, 65],[18],[120],[C],[6, 36, 66],[3],[20],[D],[24, 42, 66],[3],[20])
Hence there are exactly four equivalence classes. The position sums are sets, not multisets; the weaker invariant already distinguishes these four rows. The prior example is catalogue row 19 and belongs to class D.

= Counting all labeled extremizers

For a fixed permutation $p$, relabeling by its position map sends it to the identity and gives a bijection between extremizers containing $p$ and those containing the identity. Thus every $p$ belongs to exactly 27 extremizers. Double count the incidences $(F,p)$ with $F in cal(E)$ and $p in F$. Counting by families gives $18|cal(E)|$; counting by permutations gives $120 dot 27$. Therefore
$ |cal(E)|=frac(120 dot 27,18)=180. $

The same bijections preserve the relabeling classes. The respective numbers of normalized rows are 3, 18, 3, 3. Applying the incidence formula class by class gives the stated orbit sizes 20, 120, 20, 20. This counts actual finite sets of permutations and does not enumerate all subsets of $S_5$.

= Formal proof and reproducibility

The proofs use the native type `Finset (Equiv.Perm (Fin 5))`. The position-array encoding is connected to this type by an explicit equivalence. A common-subsequence predicate using increasing lists of positions is connected to the exact triple and quadruple predicates; the relative-order conventions are therefore part of the proof. The general certificate soundness theorem, all Boolean checks, the row validity and relabeling identities, and the incidence bijections are proved in Lean.

The base proof contains 56 modules; the classification adds 21 without changing the base. Both use Lean 4.38.0-rc2 and Mathlib revision `b7808c32e98265187e4a9da8ff7380cebbf94efc`. The independent base and incremental imports report 20 and 26 axiom checks respectively, with only the usual kernel axioms or subsets. There are checked rejecting controls for both developments. Relevant final declarations of namespace `UlamFive` are:

#table(columns:(1fr,1fr),align:left,inset:5pt,table.header([Statement],[Lean declaration]),
[Exact maximum],[`original_nonlifted_maximum`],[Normalized catalogue],[`original_catalogue_complete`],[Row validity],[`native_row_valid`],[Four exact orbits],[`original_four_exact_orbits`],[Labeled total],[`original_global_extremizer_count`],[Orbit sizes],[`original_all_orbit_sizes`])

The base proof is linked at its fixed public revision in the artifact metadata; the classification source-only archive is identified there by its exact SHA-256. Replay compiles the listed modules in order with the fixed toolchain; certificate generators are not authorities for the proof.

The result answers the exact finite instance $n=5,d=2$ of the first open question in @sun, Section 6. The graph certificate is finite, and the method does not settle the corresponding general $n,d$ question.

#bibliography("references.bib",style:"ieee",title:"References")
