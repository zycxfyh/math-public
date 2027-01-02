# Rational Heisenberg groups and finitely generated ultraproduct factors

[Original Question 6.1](https://arxiv.org/html/2612.41135v1#S6) · [Exact formal statement](P022FGTerminal.lean) · [Verification scope](P022-FG-PUBLIC-VERIFICATION.json)

For the rational Heisenberg group H(Q), there is no elementary equivalence with an ultraproduct of an arbitrary indexed family of finitely generated groups. This extends the [earlier finite-factor exclusion](../p022-heisenberg-finite-ultraproduct/README.md), including the polycyclic and finitely generated nilpotent class-at-most-two factor cases in Question 6.1.

The proof uses three first-order sentences true in H(Q): square-root surjectivity, nilpotency class at most two, and the earlier finite-domain obstruction witness. Łoś's theorem transfers the three conditions to a common ultrafilter-large set. In a finitely generated group with the first two conditions, the abelianization is finite and the set of commutator values is finite. The witness then contradicts finiteness of its definable domain.

- [Group-theoretic finiteness](P022FGGroup.lean)
- [First-order sentences and satisfaction](P022FGSentences.lean)
- [Ultraproduct theorem](P022FGTerminal.lean)
- [Audit and direct consumer](P022FGAudit.lean)

The four earlier source dependencies are carried unchanged to this compiler pin. They are not new mathematical contributions. The added theorem does not characterize the requested classes or settle the Chernikov or soluble minimax factor branches.

## Subsequent Chernikov and mixed-factor obstruction

The source-facing theorem [P022.not_ultraproduct_fg_or_periodic_radicable](P022Chernikov.lean) says that H(Q) is not elementarily equivalent to an ultraproduct of arbitrary indexed groups such that each factor is either finitely generated or equipped with the native PeriodicRadicableFiniteQuotient presentation. The latter consists of a normal subgroup with finite quotient, roots of every positive power within that subgroup, and periodicity of the entire group. The pure-presentation terminal excludes arbitrary indexed families of such groups. The theorem makes no global class-two assumption on all factors: actual first-order class-two, square-root, and witness sentences are transferred to the same ultrafilter-large set by Łoś. In a class-two periodic factor the radicable subgroup is central, so the commutator values factor through pairs of finite quotient cosets; the earlier finite-domain obstruction then applies.

Every Chernikov group supplies this structural presentation: [Martina Capasso, Liliana Lancellotti and Pavel Shumyatsky, *On Chernikov-by-nilpotent groups*, introduction and Lemma 2 (2026)](https://link.springer.com/article/10.1007/s12215-026-01402-0) recalls the radicable abelian normal finite-index residual and the equivalent locally finite minimal-condition characterization. Periodicity follows from local finiteness. The native presentation does not require finite Prüfer rank or assert an equivalence with the Chernikov definition. Thus the theorem excludes H(Q) for all Chernikov factors and arbitrary mixed finitely generated/Chernikov factors, in particular the original polycyclic and Chernikov branches of Fazyl–Markhabatov Question 6.1 for this specific group. This is not a characterization of all soluble groups, all H(K) or all soluble minimax factors, and not a complete answer to Question 6.1 or a priority claim.

- [Native actual terminal signature](chernikov-20270102/TERMINAL-CHECK.txt), [actual native qualification](chernikov-20270102/NATIVE-PROOF-RECEIPT.json), [exact source/target and receipt projection](chernikov-20270102/P022-CHERNIKOV-PUBLIC-VERIFICATION.json), [axiom audit](chernikov-20270102/AXIOM-AUDIT.json), [phase checksums](CHERNIKOV-SHA256SUMS).
- Two new positive sources, ten actual standard-three zero-sorry targets (five from each source), four cyclic-three boundary declarations and one genuine false cube-root control rejected by the native run. The check/negative original texts are archived as .lean.txt and not built.
- Seven necessary prior source modules were recompiled solely for Windows ABI at the same Lean/Mathlib pin; the Windows objects have identical individual SHA-256 digests to the prior Linux objects. Three prior source files differed only by commenting out ten old inline axiom-report directives in the Windows run. This publication retains all original public old source bytes and receipts, without copying or replacing them; the exact transform and both source hashes are in the projection. No extra mathematical result is counted from these compatibility dependencies. The earlier finite-factor owner and the earlier FG verification and pin are unchanged. Source qualification is historical native evidence, not an assertion that the public-checkout Linux replay has already completed.

## Attribution notice

Independently authored, AI-assisted Lean proof development using the pinned Lean and Mathlib APIs. Credits [Zh. G. Fazyl and N. D. Markhabatov](https://arxiv.org/abs/2612.41135v1), Question 6.1, for the original problem, and [Alvir et al.](https://arxiv.org/abs/2006.11805v2), Lemma 2.3, and Malcev's 1960 interpretation for the prior Heisenberg-group interpretation. The earlier finite-factor formalization is preserved in its original group; the four migrated modules in this new toolchain are compatibility evidence, not new mathematics. No priority claim.
