#set page(paper:"a4",margin:(x:27mm,y:23mm),numbering:"1",header:align(right)[#text(8pt,fill:luma(110))[RESEARCH MANUSCRIPT • 28 DECEMBER 2026]])
#set text(font:"Libertinus Serif",size:10.5pt,lang:"en")
#set par(justify:true,leading:0.65em)
#set heading(numbering:"1.1")
#set math.equation(numbering:"(1)")
#align(center)[#text(21pt,weight:"bold")[The edge degree–diameter problem for abelian Cayley graphs of degree four and six]
#v(7pt)
#text(10pt)[Research manuscript • 28 December 2026]]
*Abstract.* We determine the largest connected simple abelian Cayley graphs of maximum degree at most four or six whose line graph has diameter at most three. The maximal orders are 21 and 38, and the maximal edge counts are 42 and 114, respectively. In each case exactly two graph-isomorphism classes attain the bound. A Lee-ball lift reduces the problem to 26 finite groups; exact indexed rejection certificates eliminate all but 21 normalized connection sets. Closed-walk counts and bipartiteness distinguish the extremal pairs. The bounds and equality classifications are verified in Lean 4.35.

*Keywords:* Cayley graphs; line graphs; degree–diameter problem; Lee metric; finite abelian groups.

= Introduction
Cambie, Cames van Batenburg, de Joannis de Verclos and Kang @cambie study an edge degree–diameter problem related to Erdős's question on edge distances. We treat finite abelian Cayley graphs. The ordinary vertex degree–diameter problem uses related lattice coverings @dougherty, but the metric imposed here is on the line graph.

Let $G$ be a finite abelian group in additive notation and $S subset G$ satisfy $0 in.not S$ and $S=-S$. Write $C_n$ for the cyclic group of order $n$. The Cayley graph of $G$ with connection set $S$ has edges joining $x$ and $x+s$. Assume it is connected, so $S$ generates $G$. The degree is $|S|$.

#block(width:100%,inset:10pt,stroke:0.6pt+luma(100),fill:luma(247))[
*Theorem 1.* Suppose all pairs of edges of a connected simple abelian Cayley graph have line-graph distance at most three.
- For degree at most four, its order is at most 21 and its edge count at most 42. Equality in the edge bound holds precisely for the two graph-isomorphism classes represented by $op("Cay")(C_21, plus.minus {1,6})$ and $op("Cay")(C_21, plus.minus {1,8})$.
- For degree at most six, its order is at most 38 and its edge count at most 114. Equality in the edge bound holds precisely for the classes represented by $op("Cay")(C_38, plus.minus {1,7,11})$ and $op("Cay")(C_38, plus.minus {1,8,12})$.
]
These are restricted values. General graphs can have more edges: the degree-four disjointness graph on 3-subsets of a 7-element set has 70 edges and satisfies the line-diameter bound @kumar; the degree-six projective-plane construction and subdivision in @cambie give 187.

= The endpoint covering condition
For distinct edges the line-graph distance equals one plus the least vertex distance between their endpoints. An endpoint path extends to an edge walk, and a line-graph path gives an endpoint walk of length at most its length minus one. Equal edges have distance zero.

Write the closed radius-two word ball
$ B_2 = {0} union S union (S+S). $
By translation invariance, two oriented edges have endpoints $0,s$ and $x,x+t$. Their four endpoint differences are $x,x+t,x-s,x+t-s$. The line-diameter condition is equivalent to
$ G=B_2+{0,s,-t,s-t} quad "for all" s,t in S. $ <cover>
Reversing an edge changes its base point and sign. Thus it suffices to check representatives of inverse pairs and nonidentity involutions. In particular a necessary same-direction condition is
$ G=B_2+{-s,0,s}. $ <same>
The latter alone is not sufficient; the finite certificates use the full condition.

= Lifting to a Lee ball
Partition $S$ into $p$ two-element inverse pairs and $r$ nonidentity involutions, so $d=2p+r$. The generating property provides a surjective homomorphism from $ZZ^p times (C_2)^r$ sending coordinate generators to the chosen representatives. The prequotient radius-two word ball maps onto $B_2$.

If $r>0$, choose a distinguished involution in the same-direction condition. Adding this generator toggles one binary coordinate freely, leaving the remaining coordinates in a radius-two ball. The lifted cardinality, an upper bound for $|G|$, is
$ 2 sum_(q=0)^min(2,r-1) binom(r-1,q) L_(p) (2-q), $ <lift>
where $L_(p) (j)$ counts integer vectors of l1-norm at most $j$ in $ZZ^p$. At radii zero, one and two the counts are $1$, $1+2p$, and $1+2p+2p^2$, by separating the number and magnitudes of nonzero coordinates.

If $r=0$, the lifted set is the radius-two Lee ball shifted by $-e_1,0,e_1$. Fixing the other coordinates with l1-norm $j$ gives $7-2j$ possible first-coordinate values for $j=0,1,2$. In dimensions one, two and three the total sizes are 7, 23 and 51: in dimension three the count is $7+4 dot 5+8 dot 3=51$.

#figure(table(columns:(auto,auto,auto,auto),inset:5pt,stroke:0.5pt+luma(190),
table.header([Degree],[Inverse pairs],[Involutions],[Lifted bound]),
[4],[2],[0],[23],[4],[1],[2],[16],[4],[0],[4],[14],
[5],[2],[1],[26],[5],[1],[3],[24],[5],[0],[5],[22],
[6],[3],[0],[51],[6],[2],[2],[36],[6],[1],[4],[34],[6],[0],[6],[32]),
caption:[Lifted same-direction bounds in the near-maximal degrees.])
Degrees at most three have order bound at most ten; the connected edgeless graph has order one. Thus only two inverse pairs with orders 21–23, or three inverse pairs with orders 38–51, remain capable of attaining or exceeding the respective proposed bounds.

= Normalized connection sets
By the finite abelian invariant-factor theorem, an abelian group generated by $p$ elements is a product of at most $p$ cyclic groups with divisibility-ordered factors. Orders 21–23 are squarefree, hence cyclic. The three-generator range contains fourteen cyclic groups and exactly nine noncyclic invariant-factor triples:
$ (1,2,20), (1,2,22), (1,2,24), $
$ (1,3,15), (1,4,12), (1,5,10), $
$ (1,7,7), (2,2,10), (2,2,12). $
The trivial factors give a uniform representation.

Encode residues by mixed-radix integers. Use the lesser code of $s,-s$, excluding self-inverse elements. For factors $f_i$, the number of inverse-pair representatives is
$ R=(|G|-tau)/2, quad tau=product_i gcd(2,f_i). $
Here $tau$ counts all elements killed by doubling, including zero. Each admissible connection set corresponds to a strictly increasing tuple of $p$ representatives. We impose no automorphism quotient or connectivity pruning.

#figure(table(columns:(1.4fr,auto,auto,auto,auto),inset:5pt,stroke:0.45pt+luma(190),
table.header([Residual range],[Groups],[Tuples],[Rejected],[Survive]),
[Degree 4, cyclic],[3],[145],[136],[9],
[Degree 6, cyclic],[14],[20664],[20652],[12],
[Degree 6, noncyclic],[9],[12324],[12324],[0],
[Total],[26],[33133],[33112],[21]),
caption:[Exact residual domain. Tuples are not graph-isomorphism classes.])

= Finite rejection certificates
Equation @cover has a compact disproof certificate: two direction indices and a residue $x$ absent from the union of ball translates. For example, take $G=C_38$ and $S=plus.minus {1,2,3}$. Then $B_2$ is represented by consecutive integers from $-6$ through $6$. For $s=t=1$ the shifted union in Equation @same contains only residues from $-7$ through $7$. The missing residue 8 certifies rejection.

Completeness requires both validity of every rejection and coverage of the entire normalized-key domain outside the survivors. The formal proof establishes that explicit radius-two ball membership equals semantic word-ball membership, then proves soundness of the optimized row checker. Separately it proves exact equality between the literal row keys and the normalized candidate keys with the positive exceptions removed. The aggregation comprises 26 critical groups, 471 literal list definitions and 33112 rejection rows. Both row soundness and key equality are kernel-checked; the search used to discover the witnesses need not be trusted. The positive exceptions satisfy the full covering condition.

#figure(table(columns:(auto,1fr),inset:6pt,stroke:0.45pt+luma(190),
table.header([Representative],[Normalized tuples in its unit orbit]),
[$C_21$: $(1,6)$],[(1,6), (2,9), (3,10), (3,4), (5,9), (6,8)],
[$C_21$: $(1,8)$],[(1,8), (2,5), (4,10)],
[$C_38$: $(1,7,11)$],[(1,7,11), (3,5,17), (9,13,15)],
[$C_38$: $(1,8,12)$],[(1,8,12), (2,3,14), (2,5,16), (4,6,9), (4,10,13), (6,10,15), (7,8,18), (11,12,18), (14,16,17)]),
caption:[Complete survivors grouped by explicit multiplication-by-unit graph isomorphisms.])

= Extremality and nonisomorphism
The generator one implies connectedness in each representative. Their signed connection sets have the stated cardinalities, their covering properties are certified directly, and their edge counts are $frac(abs(G) abs(S),2)$. Thus both bounds are attained.

Unit orbits are not automatically graph-isomorphism classes. For degree four, exact rooted closed-walk counts at length seven are 86 in the first representative and 84 in the second. These are the coefficient of residue zero in the seventh convolution power of the connection-set indicator. Translation makes the counts independent of root, and graph isomorphisms preserve them.

For degree six, the first graph is bipartite since all generators are odd modulo 38. The second has the five-cycle $0,1,2,14,26,0$
with differences $1,1,12,12,12$ modulo 38. Hence the graphs are nonisomorphic. The normalized-key coverage and explicit unit isomorphisms therefore establish the full extremal graph-isomorphism classifications.

= Formalization
The formal statements use finite additive commutative groups, Mathlib simple graphs, and the native extended distance of the line graph over every pair of elements in the edge set. The native graph interface is connected to the covering predicate. Generator partition, Lee lifts, invariant-factor reduction, rejection checker and equality statements are separate modules.

#figure(table(columns:(1fr,1.3fr),inset:4pt,stroke:0.45pt+luma(190),
table.header([Step],[Lean file or declaration]),
[Native line distance],[AbelianSixNativeBridgeCandidate],
[Generator partition and lifts],[AbelianSixGeneratorPartitionCandidate; AbelianSixLeeLiftCandidate],
[Row validity and key coverage],[FastReject; KeyList; Erdos934Cert.AllCriticalCases],
[Degree four],[abelian4_order_classification; abelian4_edge_upper; abelian4_maximizers_iff],
[Degree six],[abelian6_order_classification; abelian6_edge_upper; abelian6_maximizers_iff],
[Nonisomorphism],[degree4_representatives_noniso; two_representatives_noniso]),
caption:[Principal modules and declarations in namespace Erdos934.AbelianSix.])
The proof was checked with Lean 4.35.0 and Mathlib revision 56a005855ea17e0b0958f73ec801ae140b0a1679. The build order contains 169 local modules; an independent import audit reports 17 named declarations using only the three standard axioms (propositional extensionality, classical choice and quotient soundness). Three controls check a valid rejection row, an invalid witness, and an omitted normalized key. The accompanying reproducibility artifact specifies the source archive, exact checksums and replay commands.

= Relation to the general problem
The extremal values above pertain to the abelian Cayley restriction of the Erdős edge-distance problem. Work on the strong clique index @kumar and asymptotic Moore bounds for line subgraphs @moore addresses the broader setting. The finite lifting and certificate method combines additive structure with graph-distance constraints, enabling both the extremum and its equality classes to be certified.

#bibliography("references.bib",title:"References",style:"ieee")
