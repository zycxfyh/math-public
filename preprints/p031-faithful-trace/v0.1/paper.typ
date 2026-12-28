#set page(paper:"a4",margin:(x:27mm,y:23mm),numbering:"1",header:align(right)[#text(8pt,fill:luma(110))[RESEARCH MANUSCRIPT • 28 DECEMBER 2026]])
#set text(font:"Libertinus Serif",size:10.5pt,lang:"en")
#set par(justify:true,leading:0.65em)
#set heading(numbering:"1.1")
#set math.equation(numbering:"(1)")
#align(center)[#text(21pt,weight:"bold")[Faithful trace, normalization, and trace colength in dimension one]
#v(7pt)
#text(10pt)[Research manuscript • 28 December 2026]]
*Abstract.* Let $R$ be a one-dimensional Noetherian local domain, and let $B$ be its normalization in its fraction field. We prove that the faithful trace of $R$, the intersection of the trace ideals of all finite faithful maximal Cohen–Macaulay modules, equals the conductor into $B$, without requiring that $B$ be finite over $R$. The finite-normalization case follows from known trace–conductor results; the upper inclusion in general follows by intersecting traces of finite monogenic overrings. Moreover, the Hilbert–Samuel multiplicities of the quotients by these trace ideals have a greatest value exactly when normalization is finite. In that case the greatest value is attained at the conductor; otherwise the finite multiplicities are unbounded, already for monogenic overrings. Both statements are verified in Lean 4.38.0-rc2 using native depth and quotient Hilbert–Samuel semantics.

*Keywords:* trace ideals; conductor; normalization; maximal Cohen–Macaulay modules; Hilbert–Samuel multiplicity.

= Introduction
Let $(R,frak(m))$ be a Noetherian local domain of Krull dimension one, with fraction field $K$ and normalization $B$ in $K$. For a finite $R$-module $M$, its trace ideal is
$ op("tr")_(R) (M)=sum_(f in op("Hom")_(R) (M,R)) f(M). $
In particular, define the faithful trace
$ op("ftr")(R)=inter.big_(M in cal(F)) op("tr")_(R) (M), $
where $cal(F)$ denotes the family of finite faithful maximal Cohen–Macaulay modules. Write $frak(c)=R:B={r in R | r B subset.eq R}$ for the conductor. Weaver @weaver, Definition 4.12 and Question 5.1, asks if the two ideals agree in dimension one; he notes the lower containment from Pérez and R.G. @perez, Proposition 4.19. Question 5.2 asks about the maximum of the Hilbert–Samuel multiplicities of quotients by faithful MCM trace ideals, and whether the faithful trace attains it.

#block(width:100%,inset:10pt,stroke:0.6pt+luma(100),fill:luma(247))[
*Theorem 1.* Under the hypotheses above, $op("ftr")(R)=frak(c)$, whether or not normalization is finite.
]
#block(width:100%,inset:10pt,stroke:0.6pt+luma(100),fill:luma(247))[
*Theorem 2.* All quotients $R "/" op("tr")_(R) (M)$ for $M in cal(F)$ have finite length. Their Hilbert–Samuel multiplicities have a greatest value if and only if $B$ is finite as an $R$-module.
- If $B$ is finite, the maximum equals $op("length")_(R) (R "/" frak(c))$ and is attained by the trace of $B$, which is $op("ftr")(R)$.
- If $B$ is not finite, the set of these finite multiplicities is unbounded, even when only modules of the form $R[b]$ with $b in B$ are used.
]
Thus the dimension-one maximum question has a finiteness criterion, rather than an unconditional existence assertion.

= The faithful MCM family and finite birational overrings
In a one-dimensional local domain, the finite faithful MCM modules are exactly the finite nonzero torsionfree modules. For completeness, a nonzero torsionfree module admits any nonzero element of $frak(m)$ as a regular element; its depth is one by the dimension bound. It is faithful. Conversely, a finite faithful depth-one module has an $M$-regular element $x in frak(m)$. If $a!=0$ annihilates any vector $v$, the nonzero ideal $(a)$ contains a power of $frak(m)$ because the domain is one-dimensional. Thus some $x^N$ annihilates $v$, and regularity forces $v=0$. Faithfulness excludes the zero module.

Let $C$ be any finite birational overring of $R$ in $K$. For each $R$-linear map $f:C->R$ and $y in C$, choose $d!=0$ in $R$ with $d y in R$. Linearity gives $d f(y)=(d y)f(1)$, hence $f(y)=y f(1)$ in $K$. Therefore the multiplier $f(1)$ is in $R:C$. Conversely any multiplier in $R:C$ defines such a map. Since $C$ contains one, the trace equals this conductor:
$ op("tr")_(R) (C)=R:C. $ <finite-trace>
This identity is Faber's Proposition 3.1 @faber, and the direct argument above recalls why it does not require $C$ to be normal.

Each $b in B$ is integral over $R$, so $C_b=R[b]$ is finite and a nonzero torsionfree module. By @finite-trace its trace is $R:C_b$. Taking the intersection over all $b$ gives
$ inter.big_(b in B) op("tr")_(R) (R[b])=inter.big_(b in B)(R:R[b])=R:B. $ <intersection>
The second equality follows by testing an arbitrary element $r in R$: the right-hand condition requires $r b in R$ for every $b$, and the left-hand side imposes that condition on every monogenic overring. This gives the upper containment of Theorem 1, including nonfinite normalization.

= The lower containment
The lower containment $frak(c) subset.eq op("ftr")(R)$ appears already in Pérez and R.G., Proposition 4.19 @perez. Here is a direct argument corresponding to the formal proof.

If $frak(c)=0$, this containment holds trivially. Otherwise choose $0!=c in frak(c)$. Multiplication by $c$ embeds $B$ into $R$ as an $R$-submodule; since $R$ is Noetherian, $B$ is finite. In particular $B$ is a Noetherian integrally closed domain of dimension one and is Dedekind.

Let $M in cal(F)$. Choose a nonzero $K$-linear map from $K ⊗_(R) M$ to $K$. The module $M$ embeds into its localization because it is torsionfree. Clearing finitely many denominators of the images of a finite generating set produces a nonzero $R$-linear functional $f:M->R$.

The $B$-ideal $J=B f(M)$ is nonzero, hence invertible. Choose elements $y_i in J^(-1)$ and $u_i in J$ with $sum_i y_i u_i=1$. Each $u_i$ is a finite $B$-linear combination of elements in $f(M)$; absorbing the coefficients into $y_i$, we can write
$ 1=sum_i y_i f(m_i), quad y_i in J^(-1), m_i in M. $
For any $c' in frak(c)$, multiplication gives $c' y_i f(M) subset.eq c' B subset.eq R$. Hence each map $c' y_i f:M->R$ contributes to the trace of $M$, and
$ c'=sum_i c' y_i f(m_i) in op("tr")_(R) (M). $
Since $M$ was arbitrary, the lower inclusion follows. With @intersection it proves Theorem 1.

In particular, when normalization is finite, the result also follows from @finite-trace applied directly to $B$ and the previously known lower containment. The intersection over finite monogenic overrings gives the general upper containment without that finiteness assumption.

= The finite-colength maximum
For every $M in cal(F)$, the nonzero functional constructed above has a nonzero image in its trace ideal $I$. A nonzero ideal in a one-dimensional Noetherian local domain is either the unit ideal or primary to the maximal ideal. Thus $R "/" I$ has finite length.

For the cyclic quotient $N=R "/" I$, the actual maximal-ideal-adic Hilbert–Samuel function satisfies
$ H_I (n)=op("length")_(R) (N "/" (frak(m)^(n+1) N))=op("length")_(R) (R "/" (I+frak(m)^(n+1))). $ <hs>
The second equality is the third isomorphism theorem for modules. Since $frak(m)^N subset.eq I$ for some $N$, this function eventually equals $op("length")_(R)(R "/" I)$. A finite-length nonzero module has degree-zero Hilbert–Samuel polynomial, with multiplicity its length; for the zero quotient use value zero.

One has the elementary equivalence
$ B "finite over" R quad <==> quad frak(c)!=0. $ <criterion>
The reverse implication was proved above. For the forward implication, a finite set of $R$-module generators for $B$ has finitely many denominators in $K$; a common nonzero denominator belongs to the conductor.

Suppose $B$ is finite. @finite-trace applies to $B$, and $B in cal(F)$. All trace ideals contain $frak(c)$ by Theorem 1. The corresponding quotient $R "/" frak(c)$ therefore has length at least that of every quotient by a trace ideal. Since the conductor actually occurs as a trace ideal, its finite length is the greatest possible value and is attained at the faithful trace.

= Nonfinite normalization and unbounded multiplicities
Suppose $B$ is not finite, so @criterion makes $frak(c)=0$. We show that even the monogenic overrings in @intersection have unbounded trace colengths.

If an ideal $I$ has quotient length at most $N$, then $frak(m)^N subset.eq I$. To see this, consider the descending filtration
$ R "/" I supset.eq frak(m)(R "/" I) supset.eq frak(m)^2 (R "/" I) supset.eq dots. $
Any equality of successive terms forces the former term to vanish by Nakayama's lemma. If $frak(m)^N(R "/" I)$ were nonzero, the first $N$ inclusions would all be strict and one more nonzero layer would remain, contradicting the length bound.

Now suppose for some natural $N$ every $R[b]$ has trace colength at most $N$. The preceding argument gives
$ frak(m)^N subset.eq inter.big_(b in B) op("tr")_(R) (R[b])=frak(c)=0, $
by @intersection. But $R$ has dimension one, so $frak(m)$ contains a nonzero element, all of whose powers are nonzero in a domain. This is a contradiction. The trace colengths of these finite faithful modules are consequently unbounded. @hs identifies them with the finite degree-zero multiplicity values, proving Theorem 2.

Notice that the zero conductor itself is not the trace of a finite faithful MCM module in this case. The quotient by the faithful trace is $R$, which has infinite length and a nonconstant Hilbert–Samuel polynomial of degree one. Its ordinary positive-dimensional multiplicity is not infinite. It is the set of finite-length quotient multiplicities that is unbounded.

= Formal proof
The Lean formulation uses Mathlib's commutative Noetherian local domains, Krull dimension, fraction field, integral closure, actual local module depth, annihilators, traces, and extended-natural module lengths. The faithful MCM class is expressed by the conjunction of finiteness, annihilator zero and depth one. The normalization is the canonical integral closure in the fraction ring; no finiteness hypothesis is inserted into the equality statement.

The finite-colength Hilbert–Samuel result uses actual quotients by the maximal-ideal powers, including the zero quotient. An eventual constant is defined by equality of the actual function to a natural number for every sufficiently large integer. The colength bridge establishes existence and uniqueness of this constant for every trace in the family.

#figure(table(columns:(1fr,1.3fr),inset:4pt,stroke:0.45pt+luma(190),
table.header([Step],[Lean declaration]),
[Finite birational trace],[traceSubmodule_eq_conductor],
[Monogenic intersection],[monoTrace_eq_normalizationConductor],
[Faithful depth-one class],[paperTraceFamily_eq_faithfulMCM],
[Question 5.1],[original_weaver_question_5_1],
[Quotient function and colength],[quotientHS_eq_actual_module_quotient; hsConstant_iff_colength],
[Question 5.2 in dimension one],[q52_one_dimensional_HS_dichotomy],
[Monogenic unboundedness],[q52_monogenic_unbounded]),
caption:[Principal declarations in namespace WeaverTrace.])

Thirteen modules for the equality and seven additional modules for the dichotomy were accepted by Lean 4.38.0-rc2 with Mathlib revision b7808c32e98265187e4a9da8ff7380cebbf94efc. The independent native import audits include nineteen and thirty-one declarations, respectively, with only propositional extensionality, classical choice and quotient soundness. The source manifest and ordered replay accompany the proof.

= Conclusion
The equality for arbitrary normalization gives a direct one-dimensional answer to Weaver's first question. The existence of a greatest degree-zero quotient multiplicity in the second question is equivalent to the finiteness of normalization. These arguments exploit the domain hypothesis, the one-dimensional length filtration, and the Dedekind structure in the nonzero-conductor case. They do not give a conclusion for higher-dimensional rings.

#bibliography("references.bib",title:"References",style:"ieee")
