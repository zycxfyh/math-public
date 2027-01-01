# Rational Heisenberg groups and finitely generated ultraproduct factors

[Original Question 6.1](https://arxiv.org/html/2612.41135v1#S6) · [Exact formal statement](P022FGTerminal.lean) · [Verification scope](P022-FG-PUBLIC-VERIFICATION.json)

For the rational Heisenberg group H(Q), there is no elementary equivalence with an ultraproduct of an arbitrary indexed family of finitely generated groups. This extends the [earlier finite-factor exclusion](../p022-heisenberg-finite-ultraproduct/README.md), including the polycyclic and finitely generated nilpotent class-at-most-two factor cases in Question 6.1.

The proof uses three first-order sentences true in H(Q): square-root surjectivity, nilpotency class at most two, and the earlier finite-domain obstruction witness. Łoś's theorem transfers the three conditions to a common ultrafilter-large set. In a finitely generated group with the first two conditions, the abelianization is finite and the set of commutator values is finite. The witness then contradicts finiteness of its definable domain.

- [Group-theoretic finiteness](P022FGGroup.lean)
- [First-order sentences and satisfaction](P022FGSentences.lean)
- [Ultraproduct theorem](P022FGTerminal.lean)
- [Audit and direct consumer](P022FGAudit.lean)

The four earlier source dependencies are carried unchanged to this compiler pin. They are not new mathematical contributions. The added theorem does not characterize the requested classes or settle the Chernikov or soluble minimax factor branches.

## Attribution notice

Independently authored, AI-assisted Lean proof development using the pinned Lean and Mathlib APIs. Credits [Zh. G. Fazyl and N. D. Markhabatov](https://arxiv.org/abs/2612.41135v1), Question 6.1, for the original problem, and [Alvir et al.](https://arxiv.org/abs/2006.11805v2), Lemma 2.3, and Malcev's 1960 interpretation for the prior Heisenberg-group interpretation. The earlier finite-factor formalization is preserved in its original group; the four migrated modules in this new toolchain are compatibility evidence, not new mathematics. No priority claim.
