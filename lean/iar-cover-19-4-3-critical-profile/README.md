# Conditional incidence and repetition profile for Cover(19,4,3)

[Original/prior 1](https://iar.center/problems?category=math-combinatorics-extremal&status=all) [Original/prior 2](https://ljcr.dmgordon.org/cover/show_cover.php?k=4&t=3&v=19). Original IAR Math.Cover.C19_4_3 and LJCR 257 <= C <= 258; exact mathematical derivation, no copied covering data.

Hypothetical 257 four-block triple cover on 19 points necessarily has two degree-55 and seventeen degree-54 vertices, a unique exceptional pair of multiplicity 12, other pairs 9, exactly 59 repeated triples, no duplicate blocks, seven exceptional and ten gap vertices with two disjoint unique-partner matchings. Necessary conditional profile only; neither existence nor nonexistence of a 257-block cover, no optimality or triangle-decomposition claim.

[Lead native theorem](IARCover1943Matchings.lean) | [Qualification](NATIVE-PUBLIC-VERIFICATION.json). 11 exact accepted modules and 63 distinct audited catalogue declarations; standard axioms or subsets, zero sorry. Actual false controls are text only outside successful builds.

- Scope iar-cover-19-4-3-critical-profile: 22 audit names; terminals IARCover1943.critical_profile, IndependentCover1943Fresh.literal_profile
- Scope iar-cover-19-4-3-repeat-structure: 41 audit names; terminals IARCover1943.exact_repeat_count, IARCover1943.no_duplicate_blocks, IARCover1943.triple_multiplicity_le_two, IARCover1943.critical_matchings, IARCover1943.matching_symm, IndependentCover1943RepeatFresh.literal_count_nodup, IndependentCover1943RepeatFresh.literal_matchings
