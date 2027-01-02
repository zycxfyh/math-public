# Revised ST conjecture with at most four attached vertices

[Original/prior 1](https://arxiv.org/html/2612.21926v1#S3) [Original/prior 2](https://doi.org/10.1016/j.jctb.2019.12.003). Du–Zhan revised ST, arXiv:2612.21926v1 section 3 Conjecture 4; the old conjecture refutation is earlier in that paper. Cameron–Thomassen rotation/parity prior acknowledged; own native graph code and generated templates.

For a finite simple graph and the specified path support disjoint from a set T of cardinality at most four, each path vertex has a T neighbour and each T vertex has at least three distinct path neighbours; a longer same-endpoint native simple path exists. Separate tagged rotations and conditional finite parity/second-closing lemmas are recorded. Not unrestricted revised ST, not a general parity-driven attachment detour or a new refutation of the old conjecture.

[Lead native theorem](IndependentFCSTFourFresh.lean) | [Qualification](NATIVE-PUBLIC-VERIFICATION.json). 27 exact accepted modules and 96 distinct audited catalogue declarations; standard axioms or subsets, zero sorry. Actual false controls are text only outside successful builds.

- Scope fc-st-four-hub-local: 32 audit names; terminals FCSTFour.four_hub_native_detour, IndependentFCSTFourFresh.literal_local
- Scope fc-st-four-bounded-native: 41 audit names; terminals FCSTFour.literal_revised_ST_four, IndependentFCSTFourBoundedFresh.literal_original_bounded4
- Scope fc-st-native-attachment-parity-foundations: 23 audit names; terminals IndependentSTParityFresh.literal_rotation, IndependentSTParityFresh.literal_second_closing


## Further exact native scope

Earlier at-most-four attached-vertex result retains its exact scope. For supplied finite degree-two direct-cycle state, symmetric loopless actual legs, protected seam, parity conditions and injective embedding, exact labelled nonclosing involution and finite closing parity yield a second closure with a hub; expanding and removing the seam yields a longer same-endpoint simple graph path containing the embedded vertices of the supplied S-state and at least one embedded hub. The theorem does not identify that S-state with the support of the supplied comparison path P. If every vertex of P is in the embedded S-set, it also certifies preservation of all P vertices. Not a proof that the needed direct-cycle state and parity subgraph arise from an arbitrary original path; not unrestricted revised ST. Du–Zhan revised ST and Cameron–Thomassen parity method credited. All sources independently authored; prior bounded4 remains separate exact scope.

[Exact terminal](IndependentSTHubFresh.lean) | [Combined qualification](NATIVE-PUBLIC-VERIFICATION.json). 20 additional accepted modules and 133 distinct audited declarations.

- Scope fc-st-native-labelled-endpoint-options: 28 audit names; terminals IndependentSTStateFresh.literal_used_source, IndependentSTStateFresh.literal_endpoint_options, FCSTParity.raw_move_actual_leg, FCSTParity.raw_moves_odd, FCSTParity.last_backtrack_mem, FCSTParity.surviving_moves_even
- Scope fc-st-native-nonclosing-flip-involution: 52 audit names; terminals FCSTParity.rotate_nonclosing, IndependentSTFlipFresh.literal_nonclosing_involution
- Scope fc-st-native-finite-labelled-second-closing: 27 audit names; terminals FCSTParity.finite_rotate_nonclosing, FCSTParity.endpoint_internal, FCSTParity.active_valid_even, FCSTParity.finite_options_even, FCSTParity.finite_closing_even, FCSTParity.finite_second_closing, FCSTParity.list_second_closing, FCSTParity.direct_closing_active, FCSTParity.second_closing_from_direct, IndependentSTFiniteFresh.literal_second_closing_from_direct
- Scope fc-st-native-hub-bearing-parity-detour: 26 audit names; terminals FCSTParity.parity_native_detour, IndependentSTHubFresh.literal_parity_detour
