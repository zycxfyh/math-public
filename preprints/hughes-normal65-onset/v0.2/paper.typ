#set page(paper: "a4", margin: (x: 27mm, y: 23mm), numbering: "1", header: align(right)[#text(8pt, fill: luma(110))[RESEARCH MANUSCRIPT • 28 DECEMBER 2026]])
#set text(font: "Libertinus Serif", size: 10.5pt, lang: "en")
#set par(justify: true, leading: 0.69em)
#set heading(numbering: "1.1")
#set document(title: "The sharp eventual winning threshold for the finite normal (6,5) sequence game")
#let theorem(body) = block(width: 100%, inset: 10pt, stroke: 0.6pt + luma(100), fill: luma(247), body)
#align(center)[
  #text(20pt, weight: "bold")[The sharp eventual winning threshold\ for the finite normal (6,5) sequence game]
  #v(8pt)
  #text(11pt, style: "italic")[A kernel-checked extension of Hughes's finite-deck theorem]
  #v(8pt)
  #text(10pt)[Research manuscript • version 0.2 • 28 December 2026]
]
*Abstract.* We determine the least natural number $k$ for which the first player wins the normal monotonic sequence game with increasing target 6 and decreasing target 5 on every finite deck of cardinality at least $k$. The value is 19. The empty position on a deck of size 18 is a draw; sizes 19 and 20 admit a first-player win, and every size from 21 onward is a first-player win. The argument extends the finite-deck work of Hughes, whose sharp finite-state reduction already yields the eventual bound 90. We use that reduction above the draw-free boundary and a separate exact three-outcome certificate adapter below it. Finite strategy tables are validated by Lean's kernel and connected to the original semantics through proved transition correspondences. The final statement is independently imported using the original definition of winning.

#text(size: 9pt)[*Keywords:* combinatorial games; monotonic subsequences; finite-deck strategy certificates; formal proof.]

= Introduction <intro>
A finite normal monotonic sequence game begins with an ordered deck. Players append distinct cards to a common row. A move wins when it produces an increasing subsequence of the designated length or a decreasing subsequence of its designated length. Unlike an ordinary last-move-wins game, a deck exhausted before a terminal subsequence is formed gives a draw. We consider the parameters $(a,d) = (6,5)$ and decks ordered as $0,1,dots,n-1$.

The game family goes back to Harary, Sagan and West @hsw1983; Albert et al. @albert2009 develop the modern game model. Hughes @hughes2026 proves the finite normal (6,5) first-player result for $n >= 90$ (Lemma 7) and explicitly asks in Section 6(2) for the earliest eventual threshold. It is an eventual statement, not a demand to classify every smaller deck. We use the prior structural reductions and a small-deck certificate adapter to determine this threshold exactly.

#theorem[
  *Theorem 1 (sharp onset).* Write $W(n)$ for the assertion that the first player wins the normal (6,5) game on an empty row in a deck of size $n$. Then
  $ forall k in NN,\ (forall n in NN, k <= n ==> W(n)) <==> 19 <= k. $
  Moreover, the empty position of size 18 is neither winning nor losing for the player to move.
] <main-theorem>

The theorem is an exact statement in the original game vocabulary, not a claim about an evaluator's output. The principal additions are the verified strategies on deck sizes 21 through 90, the normal-play three-outcome certificate adapter and its finite instances, and the final quantified assembly. The earlier finite-game machinery is Hughes's contribution. We do not address unrelated infinite-deck questions in the same Section 6(2).

= Semantics and exact state reduction <semantics>
A position $r$ is a duplicate-free ordered list of cards. A terminal position contains one of the target subsequences. At a nonterminal position the winning predicate holds if some unused card terminates the game immediately or leads to a losing position. Losing requires at least one unused card, no terminal move, and a winning successor for every legal move. This last nonemptiness requirement matters. The draw predicate used here is the conjunction of the negations of winning and losing, rather than a loss by default.

The standard Erdős–Szekeres argument bounds the length of a nonterminal row by $(6-1)(5-1)=20$: for each played card attach the longest increasing and decreasing subsequence lengths ending there. Two distinct cards at different indices cannot have identical pairs, and the possible pairs form a $5 times 4$ rectangle. Thus every play reaching 21 distinct cards has already terminated. In particular, all initial decks of size at least 21 are draw-free. This does not give determinacy for sizes 18, 19, or 20.

== Ordered fibres
For an unused card $v$, let $f$ be the largest length of an increasing subsequence among the played cards whose values are strictly below $v$. Let $g$ be the analogous decreasing subsequence length for played values strictly above $v$. Equal pairs $(f,g)$ define a fibre. These fibres are ordered because $f$ is nondecreasing and $g$ nonincreasing along the deck. The labels, fibre sizes, and terminal indicator are the state data. A move with label $(f,g)$ wins immediately when $f+1>=6$ or $g+1>=5$.

If an internal card is selected in a fibre, the number of remaining cards on each side of that card determines the subdivision. Within the original fibre, the label becomes $(f,g+1)$ on the smaller side and $(f+1,g)$ on the greater side; updates of other fibres use the corresponding maximum rule. Equal resulting labels combine. This is why individual identities of cards need not be stored once the ordered fibres are known. The formal development reuses the exact forward and backward transition lemmas in the upstream repository @run-game; it does not infer equivalence merely from agreement on a finite sample.

= The draw-free tail: decks of size at least 21 <tail>
The original SharpFin reduction @hughes2026, Section 3 Step 7, removes moves that would give the other player an immediate win and caps the surviving fibres. In a position without an immediate winning move, a label on the decreasing boundary permits only the least unused card as a safe move; the increasing boundary permits only the greatest. At their intersection every move gives a terminal reply when a second unused card exists. The hypothesis $n>=21$ guarantees this nontriviality in the situation covered by the reduction. Zero cap in this corner therefore has a semantic justification; it is not a general deletion of all terminal or exhausted fibres.

For a live label put $x=5-f$ and $y=4-g$. The inherited sharp cap is
$ C(f,g)=binom(x+y,x)-binom(x+y-2,x-1)-1. $ <cap-formula>
At interior labels with positive cap the two child caps satisfy the Pascal recurrence
$ C(f,g)=C(f+1,g)+C(f,g+1)+1. $
The split and merge rules preserve the clipped state in both directions. For example, at $(1,0)$ the caps are $C(1,0)=49$ and $C(1,1)=C(2,0)=24$. If the true fibre contains 51 cards and a choice leaves 10 smaller and 40 larger, the clipped pair is $(10,24)$. A choice in its 49-card representative leaving 10 and 38 gives the same pair. Conversely, an unsaturated side specifies the rank from an end; when both sides are saturated there is room to realize the split. The already proved upstream bisimulation handles the boundary rules and the merging of fibres; the example alone is not its proof.

#figure(
  table(columns: (1fr, 1fr, 1fr), inset: 6pt, stroke: 0.45pt + luma(170),
    table.header([Label], [Cap], [Interpretation]),
    [$(0,0)$], [90], [Initial fibre],
    [$(1,0)$], [49], [Cards above fifth opening],
    [$(1,1)$], [24], [Smaller part after second move],
    [$(2,0)$], [24], [Larger part after second move],
  ), caption: [Selected caps for normal (6,5). The 24 + 24 + 1 relation allows exact clipping of a split.]
) <caps>

After a fifth-smallest opening there are four smaller cards and $n-5$ larger cards. The two labels are $(0,1)$ and $(1,0)$. The right fibre saturates at 49 once $n>=54$, so the clipped opening state then stabilizes. Our actual certified tail is obtained without relying on a separate unproved stabilization shortcut: the original root cap is 90, every root size from 21 through 90 is certified, and the established reduction transfers the claim to all larger $n$.

== Finite certificates for the tail
In the P-only scheme a node represents a nonterminal losing position. Every allowed move must admit an immediate terminal response or a packed response leading back to an already certified losing node. The soundness induction uses the upstream finite-game correspondence and the decreasing move budget; a successful finite table is not itself an axiom about the real game. The introduced strategy table contains 7,181 P-nodes. It covers 104,358 replies before deduplication and validates 97,334 distinct reply entries after deduplication. The root witnesses are checked by ordinary reduction in the Lean kernel, and the final transfer theorem is `RunGameZ.SharpOnset.normal_6_5_fin_ge_21` in the companion tail source archive. This proves the tail clause of Theorem 1.

= The three critical decks: 18, 19 and 20 <small>
Using the draw-free P-only method without modification below size 21 would be unsound if exhaustion were treated as a loss. Here the exact finite-fibre representation replaces the sharper safety-pruned representation. It retains dead-fibre nonemptiness and uses the original two-way `Matches3` transition lemmas. The additional adapter checks normal, not misère, play. The proof measure on duplicate-free concrete rows is the number of unused cards; it decreases after each move. The two certificate notions are deliberately different.

== Losing and non-winning certificates
A P certificate checks that a row is nonterminal, has no immediate terminal move, and has at least one legal live choice. For each legal move, a certified terminal reply or a certified reply into another P state establishes the opponent's winning predicate. Induction yields the original `NormalLoss` for the row. A witnessed move into the P table yields the original `NormalWin` for its predecessor. The proven adapter statements `verifiedLoss` and `verifiedWin` encode these arguments.

An NW certificate proves the negation of winning. Exhaustion is allowed because an exhausted nonterminal row has no winning move. For every legal move, the proof excludes a losing successor: the opponent either has an immediate win, is exhausted, or has a certified nonterminal reply into a non-winning position. The last case contradicts a losing predicate, which would require every successor to be winning. This induction proves `verifiedNotWin` without invoking draw-free determinacy. An explicit safe opening into NW excludes loss of the initial row. These two negations give a draw, not merely a failed strategy search. The soundness conclusion is `verifiedDraw`.

== Exact results and witnesses
The P table shared between sizes 19 and 20 has 8,322 nodes and 87,923 deduplicated child checks. Of these, 49,234 are immediate terminal replies and 38,689 are packed replies. The exact rank witness is constructed through `rank5Matches`: the selected card is `4 : Fin n`, i.e. the fifth-smallest card. The Lean statements `fin19_rank5_loses_for_next` and `fin20_rank5_loses_for_next` prove the losing predicates on the corresponding singleton rows. The independent root statements `fin19_win` and `fin20_win` establish the desired winning predicates at the empty rows.

The NW table for size 18 has 6,970 nodes and 65,499 checks, comprising 30,952 immediate wins, three exhaustion cases and 34,544 packed replies. The resulting statement `fin18_draw` excludes both `NormalWin` and `NormalLoss` for the original empty row. The exact row-to-fibre adapter guards the end-of-deck semantics. Neither an unproved monotonicity assumption in $n$ nor the success of a misère evaluator is used.

= Assembly and formal theorem correspondence <assembly>
With the tail and two winning boundary cases proved, $W(n)$ holds for every $n>=19$. If $k>=19$, all $n>=k$ are among those wins. If $k<19$, then $k<=18$; the quantifier over $n>=k$ includes the deck of size 18, which is not a win. This proves both implications of Theorem 1. It is not necessary to know whether any smaller deck is winning in isolation.

The final independent consumer imports the exact original predicate:
#block(fill: luma(247), inset: 7pt, width: 100%)[
  #raw("theorem exact_original_statement (k : ℕ) :\n    (∀ n : ℕ, k ≤ n →\n      RunGameZ.NormalWin 6 5 ([] : List (Fin n))) ↔\n    19 ≤ k :=\n  RunGameZ.SharpOnset.eventualFirstWin_iff k", lang: "lean")
]
#text(9pt)[Source: `IndependentAudit.lean`, exact qualified research packet.]

#figure(table(columns: (1.25fr, 2.1fr), inset: 5pt, stroke: 0.4pt + luma(175),
 table.header([Mathematical obligation], [Qualified declaration and file]),
 [Tail $n>=21$], [`SharpOnset.normal_6_5_fin_ge_21`\ `SharpOnset/Opening.lean` (companion)],
 [19, 20 win; chosen opening], [`Normal65Small.fin19_win`, `fin20_win` and rank-5 lemmas\ `Normal65SmallPResult.lean`],
 [18 draw], [`Normal65Small.fin18_draw`\ `Normal65SmallNWResult.lean`],
 [Eventual threshold], [`SharpOnset.eventualFirstWin_iff`\ `SharpOnsetFinal.lean`],
 [Original predicate independent import], [`exact_original_statement`, `exact_original_draw18`\ `IndependentAudit.lean`],
 ), caption: [Claim-to-source mapping. RunGameZ is the namespace for the extension declarations except the two independent audit wrappers.]) <decl-map>

= Formalization <artifact>
The extension uses the exact upstream RunGameZ source at commit `6a5ced7edf8e6040d5bdf36c3a82533d00639279` @run-game, Lean 4.35.0 and Mathlib commit `56a005855ea17e0b0958f73ec801ae140b0a1679`. Upstream tracked sources were unchanged. The proof artifacts consist of new source overlays and finite proof data. The generators are not trusted to give a correct result: the checker proves the finite conditions and the formal soundness theorems transfer them to the original game.

#figure(table(columns: (1.2fr, 1fr, 1.4fr), inset: 5pt, stroke: 0.45pt + luma(175),
 table.header([Certificate family], [Nodes], [Deduplicated checks]),
 [SharpFin tail], [7,181], [97,334],
 [Exact P], [8,322], [87,923],
 [Exact NW], [6,970], [65,499],
 [Total], [22,473], [250,756],
 ), caption: [Counts refer to records in the three proof families, not a census of distinct concrete rows or an estimate of general game complexity.]) <counts>

The qualification checked 384 leaf shards and completed 3,587 Lake jobs. An independent import checked the main theorem and draw, using only the three standard Lean axioms. The archived finite-checking control rejects an incorrect packed tail reply. Exact source hashes, qualification scope, replay commands and archive identities are in `ARTIFACT.md`.

= Prior work, scope and next questions <discussion>
The early finite table @hsw1983 stops short of the present normal parameters in its reported parameter range. The later paper @albert2009 distinguishes normal from misère results; the recorded finite normal examples in its Section 4.1 are not this exact threshold, and its (6,5) finite misère data do not imply our theorem. The later open-problem list @nowakowski2025 concerns eventual wins more broadly. Hughes's precise question @hughes2026 supplies the direct context. The companion commit inspected from 25 December 2026 contains the previous bound 90; the surveyed sources did not contain the value 19 for this exact eventual threshold.

The present result is restricted to the finite normal (6,5) eventual first-player onset, with exact draw at 18 and explicit first moves at 19 and 20. It does not classify all smaller decks, prove the analogous misère value, or extend to the unresolved infinite-order questions. A compact human proof explaining the threshold without the strategy tables would be particularly valuable; no such proof is claimed. Other parameter pairs may benefit from the exact finite three-outcome adapter, but no general threshold formula or complexity improvement is proved here.

#bibliography("references.bib", style: "ieee", title: "References")
