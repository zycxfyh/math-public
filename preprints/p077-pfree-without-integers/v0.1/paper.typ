#set page(paper: "us-letter", margin: (x: 1.2in,y: 1.15in), numbering: "1")
#set text(font: "New Computer Modern",size: 11pt)
#set par(justify: true,leading: .65em)
#align(center)[#text(size:15pt,weight:"bold")[A literal-form observation on $cal(P)$-free games without integers]

29 December 2026, version 0.1]

= The literal formulation
<the-literal-formulation>
Huntemann, Maciosowski and Milley #cite(<hmm>, supplement: [Section 4, Open Problem 4.1]) ask
about recursive comparison modulo the $cal(P)$-free forms of universes
without integers, including the dicot universe. Their Section 1
specifies literal forms, rather than games equivalent to a $cal(P)$-free
form. With that convention the tester set in the question has a
particularly simple description.

Use short ordinary game forms with set-valued Left and Right options.
Write $0 = { divides }$, $1 = { 0 divides }$, $- 1 = { divides 0 }$ and
$* = { 0 divides 0 }$. Under misère play the player with no available
move wins; $cal(P)$ denotes the outcome where the second player wins.
Say that a form is $cal(P)$-free if neither the form itself nor any
follower has outcome $cal(P)$. For a set $A$ of forms let $"pf"\(A\)$ be
its subset of literal $cal(P)$-free forms, as in #cite(<hmm>, supplement: [Section 1]).

#block[
#strong[Proposition 1.] Let $A$ be a nonempty hereditary set of ordinary game forms. Suppose
that $1 in.not A$ and that $- 1 in A$ implies $1 in A$. Then
$ "pf"\(A\)= { 0 } . $ Equality here is equality of sets of literal
forms.

]
#block[
#emph[Proof.] By well-foundedness of the follower relation, every
nonempty hereditary set contains a terminal form. Its two option sets
are empty, so it is literally $0$. Both players win going first at $0$
under misère play, and there are no followers. Thus $0 in "pf"\(A\)$.

For the converse, induct on the $cal(P)$-free form $G in A$. Heredity
ensures that every immediate follower lies in $A$  the defining
recursion ensures that it is $cal(P)$-free. By the induction hypothesis
each such follower is literally $0$. Each of the two option sets is
therefore either empty or the singleton ${ 0 }$. If both are empty,
$G = 0$. If exactly one is the singleton, the form is literally $1$ or
$- 1$, both excluded by hypothesis. If both are the singleton, the form
is $*$. The first player at $*$ must move to $0$, where the second
player wins by having no move. Hence $*$ has outcome $cal(P)$, contrary
to the hypothesis on $G$.~◻

]
This applies to any nonempty universe without integers: its hereditary
and conjugate closures give the hypotheses, since the presence of $1$ in
a universe implies the presence of every integer by repeated addition
and conjugation. In particular, $1$ is not a dicot form, so the dicot
universe is included. No blocking or outcome-stability assumption is
necessary.

= Restricted tests and external forms
<restricted-tests-and-external-forms>
Write $L\(G\)$ and $R\(G\)$ for the propositions that Left, respectively
Right, wins when moving first. The standard outcome order, with Left's
preference, can equivalently be expressed as
$ o\(G\)gt.eq o\(H\)quad arrow.l.r.double quad\(L\(H\)arrow.r.double L\(G\)\)thick and thick\(not R\(H\)arrow.r.double not R\(G\)\). $
By the preceding proposition and the identity $G + 0 = G$, Definition
1.1 of #cite(<hmm>) gives the following immediate consequence.

#block[
#strong[Corollary 1.] For arbitrary ordinary game forms $G,H$, without requiring membership
in $A$,
$ G gt.eq_("pf"\(A\)) H quad arrow.l.r.double quad o\(G\)gt.eq o\(H\). $
If both tested forms themselves belong to $"pf"\(A\)$, they are both
literally zero, so the comparison always holds.

]
For short games the outcome on the right can be computed recursively: a
player with no move wins, and otherwise wins precisely if some legal
option loses for the opponent when the opponent is to move. Thus the
literal tester interpretation of the question reduces to the ordinary
outcome recursion. This observation does not decide comparisons modulo
the whole dicot universe, nor does it classify forms that are equivalent
to a $cal(P)$-free form under another comparison relation. Those are
distinct questions.

= Formal semantic check
<formal-semantic-check>
The independently checked Lean statement
`PFreeSemantic.literal_pfree_iff_zero` uses a well-founded ordinary-form
interface with extensional option sets and the two misère outcome
recursions. The nonempty hereditary predicate and exclusion of literal
$1$, together with $- 1 in A arrow.r.double 1 in A$, are explicit
assumptions. The declarations `arbitrary_comparison` and
`eligible_comparison` formalize the corollary, with the former requiring
the right identity for addition. The latter needs only reflexivity,
since both eligible forms are zero.

A separate four-form model on $0,1,- 1,*$ verifies the no-integer
singleton fixture, rejects $*$ as $cal(P)$-free, and verifies that $1$
is a nonzero $cal(P)$-free form when admitted. Thus the exclusion of $1$
cannot simply be dropped. The two-module generic semantic development is
kernel-verified in Lean 4.38.0-rc2. An adaptation to the precise
upstream `OrdinaryForm` API accompanying #cite(<hmm>), pinned to Lean 4.37.1, is
a separate static source candidate, not a compiled part of that project.
The observation rests on the literal definitions; it is not proposed as
a new general comparison theorem.

#bibliography("references.bib")
