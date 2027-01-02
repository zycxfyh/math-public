import Q810CrossClassify
import Q810JoinAudit

namespace Q810
open SimpleGraph

def path3Query : Query (Fin 3) := Query.endpoints 0 1 (by decide) {2}

theorem star3_nonadj01 : ¬ star3.Adj 0 1 := by
  intro h
  exact ((SimpleGraph.sdiff_adj Top3 (SimpleGraph.edge 0 1) 0 1).mp h).2
    ((SimpleGraph.edge_adj _ _ _ _).mpr ⟨Or.inl ⟨rfl,rfl⟩,by decide⟩)

theorem star3_cut_side : SideMiss star3 part3 0 2 path3Query := by
  refine ⟨by decide,by decide,Or.inl rfl,?_⟩
  intro w _ h0 h2
  have h0v : w.val ≠ 0 := fun e => h0 (Fin.ext e)
  have h2v : w.val ≠ 2 := fun e => h2 (Fin.ext e)
  have he : w = 1 := by
    apply Fin.ext
    have hb := w.isLt
    change w.val = 1
    omega
  subst w
  exact ⟨by decide,star3_nonadj01⟩

theorem star3_cut_mismatch :
    path3Query ∈ mismatches star3 (star3 \ SimpleGraph.edge 0 2) :=
  (cross_delete_mismatch_iff star3 part3 star3_cross 0 2
    (by decide) (by decide) path3Query).mpr (Or.inl star3_cut_side)

def part4 : Finset (Fin 4) := {0,1}

abbrev Top4 : SimpleGraph (Fin 4) := ⊤

def squareQuery : Query (Fin 4) := Query.endpoints 0 2 (by decide) {1,3}

theorem top4_cross : CrossComplete Top4 part4 := by
  intro u v hu hv
  exact fun e => hv (e ▸ hu)

theorem square4_not_mismatch :
    squareQuery ∉ mismatches Top4 (Top4 \ SimpleGraph.edge 0 2) := by
  intro hm
  rcases (cross_delete_mismatch_iff Top4 part4 top4_cross 0 2
    (by decide) (by decide) squareQuery).mp hm with h | h
  · have hb := h.2.2.2 3 (by decide) (by decide) (by decide)
    exact (by decide : (3 : Fin 4) ∉ part4) hb.1
  · have hb := h.2.2.2 1 (by decide) (by decide) (by decide)
    exact ((mem_opposite part4 1).mp hb.1) (by decide)

def triangleQuery : Query (Fin 3) := Query.endpoints 0 2 (by decide) {1}

theorem triangle3_not_mismatch :
    triangleQuery ∉ mismatches Top3 (Top3 \ SimpleGraph.edge 0 2) := by
  intro hm
  rcases (cross_delete_mismatch_iff Top3 part3 top3_cross 0 2
    (by decide) (by decide) triangleQuery).mp hm with h | h
  · have hb := h.2.2.2 1 (by decide) (by decide) (by decide)
    exact hb.2 (by decide : Top3.Adj 0 1)
  · have hb := h.2.2.2 1 (by decide) (by decide) (by decide)
    exact ((mem_opposite part3 1).mp hb.1) (by decide)

end Q810

-- #print axioms Q810.mem_opposite
-- #print axioms Q810.cross_opposite
-- #print axioms Q810.adj_after_other
-- #print axioms Q810.adj_after_left
-- #print axioms Q810.induced_delete_eq_absent
-- #print axioms Q810.mismatch_retains_deleted
-- #print axioms Q810.reach_pivot
-- #print axioms Q810.side_miss_of_all_extra
-- #print axioms Q810.side_miss_not_connected
-- #print axioms Q810.cross_delete_mismatch_iff
-- #print axioms Q810.star3_nonadj01
-- #print axioms Q810.star3_cut_side
-- #print axioms Q810.star3_cut_mismatch
-- #print axioms Q810.top4_cross
-- #print axioms Q810.square4_not_mismatch
-- #print axioms Q810.triangle3_not_mismatch
