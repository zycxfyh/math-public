# Historical exact height-four verification

Lean 4.35.0 (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`) and Mathlib
`56a005855ea17e0b0958f73ec801ae140b0a1679`. Reuses the separately
verified exact height-three source closure. Eleven modules, including
the final independent import, exited zero; twenty axiom reports contained
only the standard three axioms or none. Seven arithmetic boundary checks
and three logical negative controls passed. The successful native
compiler time was 45.088 seconds.

- Original source archive SHA-256: `3559138d7c667e1ba4ae07d7535b4af6854c6c12cf523bb760cb250e3d016a62`.
- Full historical verification archive SHA-256: `b2c64038e7f97eaae09557ee09f92c6d5a3ec36fd97d36950853ef26a1f52092`.
- Historical receipt SHA-256: `511d5a97f1e30f368139cdbeb2b08c94aa46f3388d3bd400a253695e717aec6c`.
- Independent native audit log SHA-256: `94d48e20b56f3761de1db854a9258325507b52d765c7a8ff9d219b9793be8d4f`.
- Final theorem source SHA-256: `acfcc352a394dcef064f2f3a1dfcd125dc9156695545b2a27571c715ba6b0c5e`.
- Public source manifest SHA-256: `91f559b42bd48644c4bc6cfa821d2b322f394ea995e1eb64dbd796a7ea9a1565`.

Height four has not received an additional external checker replay;
the earlier height-three dual-checker evidence does not apply to
the new counterexample. No fresh public-repository replay, new 4.38
qualification, priority or peer review has been established. Historical
raw logs, compiled objects and host information are excluded.

Selected mathematical axiom output from the independent native import:

```text
'NCIHeight4.Sharp.height_four_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
'NCIHeight4.Counting.actual_marking_exists' depends on axioms: [propext, Classical.choice, Quot.sound]
'NCIHeight4.Counting.fewer_candidates_than_scale' depends on axioms: [propext, Classical.choice, Quot.sound]
'NCIHeight4.Counting.first_moment' depends on axioms: [propext, Classical.choice, Quot.sound]
'NCIHeight4.Counting.second_moment' depends on axioms: [propext, Classical.choice, Quot.sound]
'NCIHeight4.Counting.many_short_lines_fixed' depends on axioms: [propext, Classical.choice, Quot.sound]
'NCIHeight4.Counting.finite_first_moment_finset' depends on axioms: [propext, Classical.choice, Quot.sound]
'NCIHeight4.Affine.fixedPrime' depends on axioms: [propext, Classical.choice, Quot.sound]
'NCIHeight4.no_five_strict_edges' depends on axioms: [propext, Classical.choice, Quot.sound]
'NCIHeight4.four_strict_edges' depends on axioms: [propext, Classical.choice, Quot.sound]
'NCIHeight4.Mobius.mobius_exists_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
'NCIHeight4.Block.mu_line_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'NCIHeight4.Block.actual_admissibility' depends on axioms: [propext, Classical.choice, Quot.sound]
'NCIHeight4.residual_tree' depends on axioms: [propext, Classical.choice, Quot.sound]
'NCIHeight4.no_winning_tree' depends on axioms: [propext, Classical.choice, Quot.sound]
'NCIHeight4.Family.familyDaPushforward' depends on axioms: [propext, Classical.choice, Quot.sound]
'NCIHeight4.Family.no_family_expression' depends on axioms: [propext, Classical.choice, Quot.sound]
'NCIHeight4.Audit.duplicate_principal_rejected' does not depend on any axioms
'NCIHeight4.Audit.subtract_principal_from_empty_rejected' does not depend on any axioms
'NCIHeight4.Audit.incorrect_pair_count_not_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
```
