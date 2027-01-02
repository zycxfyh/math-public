import Q810SideCount

namespace Q810
open SimpleGraph
variable {V : Type*} [LinearOrder V] [Fintype V]

def pivotQuery (u v : V) (huv : u ≠ v) : Query V :=
  queryWithOther u v huv {u,v} (by simp) (by simp)

theorem pivotQuery_data (u v : V) (huv : u ≠ v) :
    (pivotQuery u v huv).kept = {u,v} ∧
    (((pivotQuery u v huv).left = u ∧ (pivotQuery u v huv).right = v) ∨
      ((pivotQuery u v huv).left = v ∧ (pivotQuery u v huv).right = u)) :=
  queryWithOther_data _ _ _ _ _ _

theorem side_of_pair (G : SimpleGraph V) (A : Finset V) (u v : V) (q : Query V)
    (ht : q.kept = {u,v}) (hp : q.left = u ∨ q.right = u) :
    SideMiss G A u v q := by
  refine ⟨?_,?_,hp,?_⟩
  · rw [ht]
    simp
  · rw [ht]
    simp
  · intro w hw hwu hwv
    rw [ht] at hw
    have he : w = u ∨ w = v := by simpa using hw
    exact False.elim (he.elim hwu hwv)

theorem sideClass_inter (G : SimpleGraph V) (A : Finset V) (u v : V) (huv : u ≠ v) :
    sideClass G A u v ∩ sideClass G (opposite A) v u = {pivotQuery u v huv} := by
  classical
  ext q
  constructor
  · intro h
    obtain ⟨hx,hy⟩ := Finset.mem_inter.mp h
    have hU := (mem_sideClass _ _ _ _ _).mp hx
    have hV := (mem_sideClass _ _ _ _ _).mp hy
    have ht : q.kept = {u,v} := by
      ext w
      constructor
      · intro hw
        by_cases hwu : w = u
        · simp [hwu]
        by_cases hwv : w = v
        · simp [hwv]
        have hA := (hU.2.2.2 w hw hwu hwv).1
        have hB := (hV.2.2.2 w hw hwv hwu).1
        exact False.elim (((mem_opposite A w).mp hB) hA)
      · intro hw
        have he : w = u ∨ w = v := by simpa using hw
        exact he.elim (fun e => e.symm ▸ hU.1) (fun e => e.symm ▸ hU.2.1)
    have hp : (q.left = u ∧ q.right = v) ∨ (q.left = v ∧ q.right = u) := by
      rcases hU.2.2.1 with hl | hr <;> rcases hV.2.2.1 with hh | hh
      · exact False.elim (huv (hl.symm.trans hh))
      · exact Or.inl ⟨hl,hh⟩
      · exact Or.inr ⟨hh,hr⟩
      · exact False.elim (huv (hr.symm.trans hh))
    exact Finset.mem_singleton.mpr (query_eq_of_pair hp (pivotQuery_data u v huv).2
      (ht.trans (pivotQuery_data u v huv).1.symm))
  · intro hq
    have he := Finset.mem_singleton.mp hq
    subst q
    have hdata := pivotQuery_data u v huv
    have he : ({u,v} : Finset V) = {v,u} := by
      ext x
      simp [or_comm]
    apply Finset.mem_inter.mpr
    refine ⟨(mem_sideClass _ _ _ _ _).mpr ?_,(mem_sideClass _ _ _ _ _).mpr ?_⟩
    · exact side_of_pair G A u v _ hdata.1
        (hdata.2.elim (fun h => Or.inl h.1) (fun h => Or.inr h.2))
    · exact side_of_pair G (opposite A) v u _ (hdata.1.trans he)
        (hdata.2.elim (fun h => Or.inr h.2) (fun h => Or.inl h.1))

theorem cross_mismatches_union (G : SimpleGraph V) (A : Finset V)
    (hc : CrossComplete G A) (u v : V) (hu : u ∈ A) (hv : v ∉ A) :
    mismatches G (G \ SimpleGraph.edge u v) =
      sideClass G A u v ∪ sideClass G (opposite A) v u := by
  classical
  ext q
  simp only [Finset.mem_union,mem_sideClass]
  exact cross_delete_mismatch_iff G A hc u v hu hv q

theorem cross_delete_distance (G : SimpleGraph V) (A : Finset V)
    (hc : CrossComplete G A) (u v : V) (hu : u ∈ A) (hv : v ∉ A) :
    distance G (G \ SimpleGraph.edge u v) =
      choiceCount (nonneighborRest G A u).card +
      choiceCount (nonneighborRest G (opposite A) v).card - 1 := by
  classical
  have huv : u ≠ v := fun e => hv (e ▸ hu)
  have hu' : u ∉ opposite A := fun h => ((mem_opposite A u).mp h) hu
  unfold distance
  rw [cross_mismatches_union G A hc u v hu hv,Finset.card_union,
    sideClass_card G A u v huv hv,sideClass_card G (opposite A) v u huv.symm hu',
    sideClass_inter G A u v huv,Finset.card_singleton]

theorem top_nonneighbor_empty (A : Finset V) (u : V) :
    nonneighborRest (⊤ : SimpleGraph V) A u = ∅ := by
  ext w
  simp only [Finset.notMem_empty,iff_false,mem_nonneighborRest]
  intro h
  exact h.2.2 h.2.1.symm

theorem top_cross_delete_one (A : Finset V) (u v : V) (hu : u ∈ A) (hv : v ∉ A) :
    distance (⊤ : SimpleGraph V) (⊤ \ SimpleGraph.edge u v) = 1 := by
  have hc : CrossComplete (⊤ : SimpleGraph V) A := by
    intro x y hx hy
    exact fun e => hy (e ▸ hx)
  rw [cross_delete_distance _ A hc u v hu hv,top_nonneighbor_empty A u,
    top_nonneighbor_empty (opposite A) v] <;> rfl

end Q810
