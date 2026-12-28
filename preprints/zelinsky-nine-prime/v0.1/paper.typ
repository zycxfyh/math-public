#set page(paper:"a4",margin:(x:27mm,y:23mm),numbering:"1",header:align(right)[#text(8pt,fill:luma(110))[RESEARCH MANUSCRIPT • 28 DECEMBER 2026]])
#set text(font:"Libertinus Serif",size:10.5pt,lang:"en")
#set par(justify:true,leading:0.65em)
#set heading(numbering:"1.1")
#set math.equation(numbering:"(1)")
#align(center)[#text(21pt,weight:"bold")[Zelinsky's conjecture with nine distinct prime factors: a three-pair reduction]
#v(7pt)
#text(10pt)[Research manuscript • 28 December 2026]]
*Abstract.* Zelinsky conjectured that a primitive non-deficient integer has a prime-power component strictly smaller than twice its radical. We establish the conjecture for integers with exactly nine distinct prime factors not divisible by three. Moreover, any nine-factor counterexample must have its first two prime factors equal to $(3,5)$, $(3,7)$ or $(3,11)$; the latter two cases require the radical minus twice its Euler totient to equal three. The proof combines an abundance-ratio inequality, a small-gap reduction and exact finite certificates for thirteen prefix-gap cases. All the stated reductions and the strict bound for the first class are verified in Lean 4.35.

*Keywords:* primitive non-deficient number; radical; divisor sum; prime factors; exact certificate.

= Introduction
Write $sigma(n)$ for the sum of the positive divisors of $n$. A primitive non-deficient integer is a positive integer $n$ satisfying $sigma(n)>=2n$ while every proper divisor $d$ satisfies $sigma(d)<2d$. For its factorization
$ n=product_(i=0)^8 p_i^(a_i), quad p_0<p_1<dots<p_8, $
the exponents are positive and the primes distinct. Write $R=op("rad")(n)=product_i p_i$.

Zelinsky @zelinsky conjectured that some component $p_i^(a_i+1)$ is strictly smaller than $2R$. The constant and strict inequality are essential to the formulation. Zelinsky proved the even case. Mittal and Newton @mittal proved the conjecture for at most eight distinct primes, using analytic reductions and exact computations, with extensive formal verification; their eight-prime coverage includes separately computationally closed sectors. Here we advance the nine-prime case.

#block(width:100%,inset:10pt,stroke:0.6pt+luma(100),fill:luma(247))[
*Theorem 1.* If $n$ is primitive non-deficient, has exactly nine distinct prime factors and $3 ∤ n$, then some prime $p$ dividing $n$ satisfies
$ p^(v_(p) (n)+1)<2 op("rad")(n). $
]
#block(width:100%,inset:10pt,stroke:0.6pt+luma(100),fill:luma(247))[
*Theorem 2.* If a nine-prime primitive non-deficient integer violates Zelinsky's strict bound at every prime factor, then its two smallest prime factors are either $(3,5)$, or one of $(3,7),(3,11)$ with
$ R-2 phi(R)=3. $
]
Here $phi$ is Euler's totient. The three pairs are necessary conditions for a possible counterexample; none of those remaining pairs is asserted to contain or exclude one.

= Abundance and the small integral gap
Assume that $n$ violates the strict component bound, so for every $i$ we have $p_i^(a_i+1)>=2R$. Set
$ D=product_(i) (p_i-1)=phi(R), quad g=R-2D. $
The multiplicativity of the divisor sum gives the exact identity
$ frac(sigma(n),n)=frac(R,D) product_i (1-frac(1,p_i^(a_i+1))). $ <ratio>
Each correction factor is strictly less than one, and their product is positive. Since the left-hand side is at least two, $R>2D$ and $g>0$.

Now let $m=n/p_0$, a proper divisor. By primitivity, $sigma(m)/m<2$. In the product for this ratio, the first correction is $z_0=1/p_0^(a_0)$, and the others are $z_i=1/p_i^(a_i+1)$ for $i>0$. The component assumption implies
$ sum_i z_i<=frac(p_0+8,2R). $
The elementary product inequality $product_(i) (1-z_i)>=1-sum_i z_i$ holds for $0<=z_i<=1$, by induction. Applying it to the deficient divisor $m$ shows
$ R-frac(p_0+8,2) <= R product_(i) (1-z_i)<2D. $
Consequently every hypothetical nine-prime counterexample satisfies
$ 0<2g<p_0+8. $ <small>
This is the small-gap mechanism of @mittal adapted to the nine-prime factorization. In an odd counterexample, $R$ is odd and $2D$ is even; thus $g$ is odd. The even case is excluded by Zelinsky's Proposition 6; the formal construction also derives it directly: the component bound for 2 gives $2^(a_0)>=R>=p_1$, so $2^(a_0)p_1$ is already a proper non-deficient divisor, a contradiction.

= Restricting the first two primes
For lower bounds $l_i<=p_i$ with $l_i>=2$, Equation @ratio implies
$ 2 < product_i frac(l_i,l_i-1). $ <cutoff>
Indeed the correction product is less than one, and each $x/(x-1)$ decreases for $x>1$. This inequality rules out excessive initial primes by substituting the smallest possible strictly increasing prime sequence.

If $3$ is absent, the even case leaves $p_0>=5$. The sequence starting at 7 and taking its next eight primes, namely $7,11,13,17,19,23,29,31,37$, violates Equation @cutoff. Therefore $p_0=5$. The corresponding lower vector $5,11,13,17,19,23,29,31,37$ also violates it. Since $p_1$ is a prime greater than 5, we must have $p_1=7$. Equation @small and oddness then leave precisely $g in {1,3,5}$.

If $p_0=3$, Equation @small gives $g in {1,3,5}$. The radical is zero modulo 3, while each factor $p_i-1$ for $i>0$ is zero or one modulo 3. Since $2(p_0-1)=4$, the gap is zero or two modulo 3, excluding $g=1$. For $p_1>=7$ we therefore need only investigate gaps three and five. We derive the bound $p_1<32$ from the prefix cutoff below.

= A complete finite tail test
For a prefix of the support let $P$ be its prime product, and let $B$ be twice its product of decremented primes. If $q_1,...,q_r$ are the remaining primes, the gap equation is
$ P product_(j=1)^r q_j = B product_(j=1)^(r) (q_j-1)+g. $ <gap>
Initially $P=1,B=2$; extending the prefix by $q$ replaces $(P,B)$ by $(P q,B (q-1))$ without changing $g$.

At every prefix used in the certificate, $0<g<B$. For a nonempty tail, its existence forces $P<B$: otherwise $P product q_j-B product(q_j-1)>=B$ because the difference between the two integer products is positive. Also, dividing Equation @gap by the positive tail product gives
$ frac(P,B)>product_(j) (1-1/q_j)>=1-frac(r,q_1). $
Consequently the next prime is bounded strictly by
$ (B-P)q_1<r B. $ <upper>
At the one-prime-prefix state $(P,B)=(3,4)$ and $r=8$, this yields the claimed bound $q_1=p_1<32$.

When $r>1$, the extended prefix must still have $P q_1<B (q_1-1)$; equivalently $(B-P)q_1>B$. Further, $gcd(P q_1,B (q_1-1))$ divides $g$ by the extended gap equation. Together with strict increase and primality, these are necessary conditions, not heuristic pruning. They define the explicit finite candidate interval
$ q_1<=floor(frac(r B-1,B-P)). $
The recursion tests every prime in this interval that passes these guards.

The terminal case $r=1$ has a unique possible value. Equation @gap reduces to
$ (B-P)q+g=B, quad q=frac(B-g,B-P). $ <terminal>
It is enough to check that this ratio is an integer, strictly larger than the last prefix prime, and prime. This avoids a potentially large final interval scan. If $r=0$, possible completion requires simply $P=B+g$.

For example, at prefix $(5,7)$, $P=35,B=48,r=7$. The next prime obeys $13q<336$, hence $q<=25$, and also $q>7$. The complete local candidate set is obtained by filtering the finitely many integers through primality and the divisibility guard, before applying the same recursion to each surviving child.

= Closing the branches
The three roots $(5,7,1),(5,7,3),(5,7,5)$ are excluded by the exact recursive certificate. This establishes Theorem 1.

For the first prime 3 and second prime at least 7, the bound $p_1<32$ leaves the primes $7,11,13,17,19,23,29,31$. The gap-five cases with second prime $7,13,19,31$ are impossible because that prime is 1 modulo 3: the gcd of $P=3p_1$ and $B=4(p_1-1)$ is divisible by 3 and cannot divide 5. All other closed roots, including the gap-three cases above 11, are listed in the table.

#figure(table(columns:(auto,auto,1fr),inset:5pt,stroke:0.45pt+luma(190),
table.header([First prime],[Gap],[Second primes excluded by finite certificates]),
[5],[1, 3, 5],[7 (each gap)],
[3],[3],[13, 17, 19, 23, 29, 31],
[3],[5],[11, 17, 23, 29]),
caption:[Thirteen closed prefix-gap roots. Four additional gap-five cases are excluded directly by gcd.])

The demanding root $(3,13,3)$ is split into its six exact candidate children 17, 19, 23, 29, 31, 37. Each child is verified separately and the root closure follows by complete enumeration of the allowed children. The other nine tail roots and the three base roots are certified at the root. No bound on search resources is used to infer nonexistence.

Thus if $p_1>=7$ the only possibilities left are $p_1=7$ or 11 and $g=3$. The pair $(3,5)$ is not resolved by this tail classification. Combining with the exclusion of all numbers not divisible by 3 proves Theorem 2.

= Formal proof
The original integer statement uses Mathlib's divisor sum, prime-factor set and factorization, with positivity and every proper divisor quantified. It is transported to an ordered vector of exactly nine primes with positive exponents, rather than assumed for a list of candidate supports. The product equation is expressed in natural integers and the analytic steps in exact rational arithmetic.

The recursive checker defines a proposition asserting that no increasing prime tail of the prescribed length realizes the gap equation. The proof of candidate completeness transfers every possible nonterminal tail into its finite candidate list; the terminal completeness theorem transfers a singleton tail into the exact quotient test. Induction on the remaining length proves that a true empty-tail check implies the no-tail proposition. This converts the root computations into theorems with no external search oracle.

#figure(table(columns:(1fr,1.3fr),inset:4pt,stroke:0.45pt+luma(190),
table.header([Step],[Lean declaration]),
[Factorization and primitive gap],[original_counterexample_support; primitive_gap],
[Tail candidate completeness],[fastCandidate_complete; terminalCan_complete],
[Recursive exclusion soundness],[fastEmpty_sound; checkedClosed_of_fast],
[No three],[nine_prime_without_three],
[Three-prime tail restriction],[p3_tail_exact_restriction],
[All remaining supports],[nine_prime_remaining]),
caption:[Principal declarations in namespace Zelinsky.NineDraft.])
The exact pin is Lean 4.35.0 with Mathlib revision 56a005855ea17e0b0958f73ec801ae140b0a1679. The twelve base modules and eighteen incremental tail modules were accepted. Separate native import audits checked eight base and sixteen tail declarations, all depending only on propositional extensionality, classical choice and quotient soundness. The source archives and replay order are identified in the accompanying artifact.

= Conclusion
The two theorems extend the established eight-factor result to a rigorous restricted nine-factor case and narrow the remaining ordered supports to three initial pairs. The gap constraint on the latter two pairs is independent of the exponents. The remaining $(3,5)$ sector and the gap-three sectors beginning $(3,7)$ and $(3,11)$ require further work; no conclusion for all nine-prime integers follows without closing them.

#bibliography("references.bib",title:"References",style:"ieee")
