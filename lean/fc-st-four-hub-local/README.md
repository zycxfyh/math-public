# Revised ST conjecture with at most four attached vertices

[Original/prior 1](https://arxiv.org/html/2612.21926v1#S3) [Original/prior 2](https://doi.org/10.1016/j.jctb.2019.12.003). Du–Zhan revised ST, arXiv:2612.21926v1 section 3 Conjecture 4; the old conjecture refutation is earlier in that paper. Cameron–Thomassen rotation/parity prior acknowledged; own native graph code and generated templates.

For a finite simple graph and the specified path support disjoint from a set T of cardinality at most four, each path vertex has a T neighbour and each T vertex has at least three distinct path neighbours; a longer same-endpoint native simple path exists. Separate tagged rotations and conditional finite parity/second-closing lemmas are recorded. Not unrestricted revised ST, not a general parity-driven attachment detour or a new refutation of the old conjecture.

[Lead native theorem](IndependentFCSTFourFresh.lean) | [Qualification](NATIVE-PUBLIC-VERIFICATION.json). 27 exact accepted modules and 96 distinct audited catalogue declarations; standard axioms or subsets, zero sorry. Actual false controls are text only outside successful builds.

- Scope fc-st-four-hub-local: 32 audit names; terminals FCSTFour.four_hub_native_detour, IndependentFCSTFourFresh.literal_local
- Scope fc-st-four-bounded-native: 41 audit names; terminals FCSTFour.literal_revised_ST_four, IndependentFCSTFourBoundedFresh.literal_original_bounded4
- Scope fc-st-native-attachment-parity-foundations: 23 audit names; terminals IndependentSTParityFresh.literal_rotation, IndependentSTParityFresh.literal_second_closing
