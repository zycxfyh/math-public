import Q810JoinInternal

namespace Q810
open SimpleGraph

def part3 : Finset (Fin 3) := {0,1}

abbrev Top3 : SimpleGraph (Fin 3) := ⊤
abbrev Bot3 : SimpleGraph (Fin 3) := ⊥

def star3 : SimpleGraph (Fin 3) := Top3 \ SimpleGraph.edge 0 1

theorem top3_cross : CrossComplete Top3 part3 := by
  intro u v hu hv
  exact fun he => hv (he ▸ hu)

theorem star3_cross : CrossComplete star3 part3 := by
  intro u v hu hv
  apply (SimpleGraph.sdiff_adj _ _ _ _).mpr
  refine ⟨top3_cross u v hu hv,?_⟩
  intro he
  rcases ((SimpleGraph.edge_adj (0 : Fin 3) 1 u v).mp he).1 with h | h
  · exact hv (h.2.symm ▸ (by decide : (1 : Fin 3) ∈ part3))
  · exact hv (h.2.symm ▸ (by decide : (0 : Fin 3) ∈ part3))

theorem join3_control :
    distance Top3 star3 =
      distance (Top3.induce (part3 : Set (Fin 3))) (star3.induce (part3 : Set (Fin 3))) := by
  apply join_internal_exact Top3 star3 part3 top3_cross star3_cross
  intro u v hu hv
  have hvu : u = v := by
    have onlyTwo (x : Fin 3) (hx : x ∉ part3) : x = 2 := by
      have h0 : x.val ≠ 0 := by
        intro h
        have e : x = 0 := Fin.ext h
        exact hx (e.symm ▸ (by decide : (0 : Fin 3) ∈ part3))
      have h1 : x.val ≠ 1 := by
        intro h
        have e : x = 1 := Fin.ext h
        exact hx (e.symm ▸ (by decide : (1 : Fin 3) ∈ part3))
      apply Fin.ext
      have hxlt := x.isLt
      change x.val = 2
      omega
    exact (onlyTwo u hu).trans (onlyTwo v hv).symm
  subst v
  simp

def outside3 : Query (Fin 3) := Query.endpoints 0 2 (by decide) ∅

theorem outside3_not_raised :
    ¬ ∃ q : Query (Part part3), Query.raise part3 q = outside3 := by
  rintro ⟨q,he⟩
  have hs : outside3.kept ⊆ part3 := he ▸ Query.raise_subset part3 q
  have htwo : (2 : Fin 3) ∈ part3 := hs (by simp [outside3])
  exact (by decide : (2 : Fin 3) ∉ part3) htwo

theorem outside3_missing_cross_mismatch : outside3 ∈ mismatches Top3 Bot3 := by
  apply (mem_mismatches Top3 Bot3 outside3).mpr
  intro he
  have hg : connected Top3 outside3 := by
    unfold outside3
    rw [connected_pair]
    decide
  have hb := he.mp hg
  unfold outside3 at hb
  rw [connected_pair] at hb
  exact (by decide : ¬ Bot3.Adj 0 2) hb

end Q810

#print axioms Q810.Query.ext_data
#print axioms Q810.Query.raise_injective
#print axioms Q810.Query.raise_subset
#print axioms Q810.Query.raise_exists
#print axioms Q810.connected_raise
#print axioms Q810.mismatches_restrict
#print axioms Q810.distance_restrict_count
#print axioms Q810.distance_restrict_le
#print axioms Q810.connected_of_cross_retained
#print axioms Q810.join_mismatch_subset
#print axioms Q810.join_internal_exact
#print axioms Q810.top3_cross
#print axioms Q810.star3_cross
#print axioms Q810.join3_control
#print axioms Q810.outside3_not_raised
#print axioms Q810.outside3_missing_cross_mismatch
