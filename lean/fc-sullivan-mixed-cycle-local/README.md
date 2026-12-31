# Finite directed-cycle attachment, level and middle-cut constraints

[Original question 1](https://raw.githubusercontent.com/google-deepmind/formal-conjectures/b6fe7d859c0423d83266ac31f855021101e0bb55/FormalConjectures/Other/ChudnovskySeymourSullivan.lean). Formal Conjectures Authors exact original Digraph semantics; Liang–Xu arXiv:1204.4516 and Sullivan thesis prior. No copied official objects or unrelated source. [License](LICENSE-FC-Apache-2.0.txt) · [Attribution](THIRD-PARTY-NOTICE.md).

Under specified shortest positive cycle, missing-neighbour caps and local hypotheses, exact attachment budgets, cycle windows, level monotonicity and strongly connected order bound card≤m+2; deleting a specified cycle edge gives a strict natural rank within the middle level. Only actual conditional local/whole strongly connected order and middle-level cut statements; no general SCC decomposition, global feedback arc bound or full Sullivan conjecture.

[Lead native theorem](FCSullivanGraphMiddleCut.lean) · [Qualification](NATIVE-PUBLIC-VERIFICATION.json). 24 exact accepted modules and 121 distinct catalogue declarations; standard axioms or subsets, zero sorry. Actual false controls are text only, outside successful builds.

- Scope fc-sullivan-mixed-cycle-local-obligations: 25 audit names; terminals FCSullivanLocal.mixed_card_le_three, FCSullivanLocal.cycle_mixed_card, FCSullivanLocal.two_large_missing_impossible, FCSullivanLocal.no_backward_exterior_edge, FCSullivanLocal.mutual_reach_equal_level, FCSullivanLocal.impossible_mixed_cross
- Scope fc-sullivan-original-graph-shortest-cycle-bridge: 38 audit names; terminals FCSullivanGraph.original_free_iff_no_positive_closed_walk, FCSullivanGraph.shortest_cycle_chordless, FCSullivanGraph.shortest_cycle_under_missing_cap, FCSullivanGraph.real_missing_sets_disjoint, FCSullivanGraph.actual_mixed_unique
- Scope fc-sullivan-native-exterior-cap-edges: 8 audit names; terminals FCSullivanGraph.saturated_outside_adjacent, FCSullivanGraph.outside_has_neighbor, FCSullivanGraph.other_missing_le_three, FCSullivanGraph.actual_no_receiving_to_sending
- Scope fc-sullivan-native-four-window-mixed-cross: 14 audit names; terminals FCSullivanGraph.actual_no_mixed_to_sending, FCSullivanGraph.actual_no_receiving_to_mixed
- Scope fc-sullivan-native-level-strong-order: 15 audit names; terminals FCSullivanGraph.original_strong_order_bound, FCSullivanGraph.graph_level_mono
- Scope fc-sullivan-native-middle-one-cut: 21 audit names; terminals FCSullivanGraph.middle_one_cut_rank, FCSullivanGraph.middle_one_cut_acyclic
