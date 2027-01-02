# Complete multipartite connectivity, path removal and edge toughness

[Original question 1](https://raw.githubusercontent.com/google-deepmind/formal-conjectures/b6fe7d859c0423d83266ac31f855021101e0bb55/FormalConjectures/Other/LovaszPathRemoval.lean) [Original question 2](https://raw.githubusercontent.com/google-deepmind/formal-conjectures/b6fe7d859c0423d83266ac31f855021101e0bb55/FormalConjectures/Mathoverflow/210811.lean). Two distinct original problems: Lovász path removal and MO210811 toughness. Prior native IsKConnected/Connectivity definitions from the Formal Conjectures Authors; Gollin–Milanič–Ogrin arXiv:2603.05100v1 Prop4.16/Thm1.2. The shared exact dependency modules are included once. [License](LICENSE-FC-Apache-2.0.txt) · [Attribution](THIRD-PARTY-NOTICE.md).

Two original questions share one dependency development: complete multipartite graphs have exact k+3 threshold for the stated induced-path removal property (k≥2); for a dominating edge, deletion preserves t-toughness exactly under the stated separator condition, specialized to the precise complete multipartite threshold. Lovász threshold only complete multipartite graphs, not arbitrary graphs. MO210811/Kriesell general conjecture not solved; original t-toughness remains prerequisite.

[Lead native theorem](FCLovaszMultipartiteSharp.lean) · [Qualification](NATIVE-PUBLIC-VERIFICATION.json). 15 exact accepted modules and 54 distinct catalogue declarations; standard axioms or subsets, zero sorry. Actual false controls are text only, outside successful builds.

- Scope fc-lovasz-complete-multipartite-path-removal: 24 audit names; terminals FCLovaszMultipartite.exact_multipartite_connected, FCLovaszMultipartite.no_removable_walk, FCLovaszMultipartite.graph8_no_removable_walk, FCLovaszMultipartite.graph8_no_removable_path, FCLovaszMultipartite.multipartite_lovasz_upper, FCLovaszMultipartite.short_induced_path
- Scope fc-lovasz-complete-multipartite-sharp-threshold: 8 audit names; terminals FCLovaszMultipartite.multipartite_good_iff, FCLovaszMultipartite.multipartite_threshold_isLeast
- Scope fc-dominating-edge-toughness-erasure: 11 audit names; terminals FCDominatingToughness.tough_erase_dominating_iff
- Scope fc-dominating-edge-multipartite-exact-separator: 11 audit names; terminals FCMPSeparator.exact_separator, FCMPSeparator.multipartite_tough_erase_iff
