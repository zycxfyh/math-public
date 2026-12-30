/- UNCOMPILED P074 independent native structural controls. No exhaustive
   56-vertex graph enumeration; proved cluster structure symbolically. -/
import P074BoundaryTerminal
import Mathlib.Tactic.NormNum
namespace P074
open SimpleGraph Finset
open scoped Classical

def cluster56 : SimpleGraph (Fin 14 × Fin 4) where
  Adj u v := u.1=v.1 ∧ u.2≠v.2
  symm.symm := fun _ _ h=>⟨h.1.symm,h.2.symm⟩
  loopless.irrefl := fun _ h=>h.2 rfl

theorem cluster56_clawFree : NoClaw cluster56 := by
  intro v a b c ha hb hc hab _ _
  left
  have hfirst : a.1=b.1 := ha.1.symm.trans hb.1
  exact ⟨hfirst,fun he=>hab (Prod.ext hfirst he)⟩

theorem cluster56_degree (v : Fin 14 × Fin 4) : cluster56.degree v=3 := by
  let e : Fin 4 ↪ Fin 14 × Fin 4 := ⟨fun x=>(v.1,x),fun _ _ h=>congrArg Prod.snd h⟩
  have h : cluster56.neighborFinset v=((Finset.univ : Finset (Fin 4)).erase v.2).map e := by
    ext w
    constructor
    · intro hw
      have ha := (cluster56.mem_neighborFinset v w).mp hw
      exact Finset.mem_map.mpr ⟨w.2,by simp [ha.2.symm],
        by exact Prod.ext ha.1 rfl⟩
    · intro hw
      obtain ⟨u,hu,he⟩ := Finset.mem_map.mp hw
      change (v.1,u)=w at he
      subst w
      exact (cluster56.mem_neighborFinset v (v.1,u)).mpr ⟨rfl,(Finset.ne_of_mem_erase hu).symm⟩
  -- Native degree and neighbor-card agree independently of representation.
  rw [← SimpleGraph.card_neighborFinset_eq_degree, h, Finset.card_map,
    Finset.card_erase_of_mem (Finset.mem_univ _)]
  simp

theorem cluster56_no_k6 : cluster56.CliqueFree 6 := by
  intro S hS
  obtain ⟨v,hv⟩ := Finset.card_pos.mp (by rw [hS.card_eq]; decide)
  let e : Fin 4 ↪ Fin 14 × Fin 4 := ⟨fun x=>(v.1,x),fun _ _ h=>congrArg Prod.snd h⟩
  have hsub : S⊆(Finset.univ : Finset (Fin 4)).map e := by
    intro w hw
    have hs : v.1=w.1 := by
      by_cases h:v=w
      · exact congrArg Prod.fst h
      · exact (hS.isClique hv hw h).1
    exact Finset.mem_map.mpr ⟨w.2,Finset.mem_univ _,Prod.ext hs rfl⟩
  have hh := Finset.card_le_card hsub
  simp only [Finset.card_map,Finset.card_univ,Fintype.card_fin,hS.card_eq] at hh
  omega

theorem cluster56_has_twoTriangles : ¬NoTwoTriangles cluster56 := by
  intro hh
  let T : Finset (Fin 14 × Fin 4) := {(0,0),(0,1),(0,2)}
  let U : Finset (Fin 14 × Fin 4) := {(1,0),(1,1),(1,2)}
  have hT : cluster56.IsNClique 3 T :=
    SimpleGraph.is3Clique_triple_iff.mpr (by norm_num [cluster56])
  have hU : cluster56.IsNClique 3 U :=
    SimpleGraph.is3Clique_triple_iff.mpr (by norm_num [cluster56])
  have hdis : Disjoint T U := by decide +kernel
  obtain ⟨t,ht,u,hu,he⟩ := hh T U hT hU hdis
  have ht0 : t.1=0 := by
    simp only [T,Finset.mem_insert,Finset.mem_singleton] at ht
    rcases ht with rfl|rfl|rfl <;> rfl
  have hu1 : u.1=1 := by
    simp only [U,Finset.mem_insert,Finset.mem_singleton] at hu
    rcases hu with rfl|rfl|rfl <;> rfl
  exact (by decide : (0:Fin 14)≠1) (ht0.symm.trans (he.1.trans hu1))

/-- The induced-2K3-free hypothesis cannot be dropped from the order bound:
    a disjoint union of fourteen K4 has 56 vertices, degree 3, no claws or K6. -/
theorem two_triangle_guard_essential :
    NoClaw cluster56 ∧ (∀ v,3≤cluster56.degree v) ∧ cluster56.CliqueFree 6 ∧
      54<Fintype.card (Fin 14 × Fin 4) ∧ ¬NoTwoTriangles cluster56 := by
  exact ⟨cluster56_clawFree,fun v=>le_of_eq (cluster56_degree v).symm,
    cluster56_no_k6,by norm_num,cluster56_has_twoTriangles⟩

/-- Complete graph at the stated order is not excluded by the hypotheses. -/
theorem complete55_positive :
    NoClaw (completeGraph (Fin 55)) ∧ NoTwoTriangles (completeGraph (Fin 55)) ∧
    (∀ v,3≤(completeGraph (Fin 55)).degree v) ∧
    ∃ T : Finset (Fin 55),(completeGraph (Fin 55)).IsNClique 6 T := by
  have hcl : NoClaw (completeGraph (Fin 55)) := by
    intro v a b c _ _ _ h _ _
    exact Or.inl h
  have h2 : NoTwoTriangles (completeGraph (Fin 55)) := by
    intro T U ht hu hdis
    obtain ⟨t,htm⟩ := Finset.card_pos.mp (by rw [ht.card_eq]; decide)
    obtain ⟨u,hum⟩ := Finset.card_pos.mp (by rw [hu.card_eq]; decide)
    exact ⟨t,htm,u,hum,fun he=>Finset.disjoint_left.mp hdis htm (he.symm ▸ hum)⟩
  have hd : ∀ v,3≤(completeGraph (Fin 55)).degree v := by
    intro v
    rw [SimpleGraph.complete_graph_degree]
    norm_num
  refine ⟨hcl,h2,hd, ?_⟩
  apply order_ge55_has_k6 _ hcl h2 ?_ (by simp)
  intro v
  rw [← SimpleGraph.ncard_neighborSet]
  have h := hd v
  rw [← SimpleGraph.ncard_neighborSet] at h
  exact h

#print axioms no_k6_order_le54
#print axioms order_ge55_has_k6
#print axioms two_triangle_guard_essential
#print axioms complete55_positive
end P074
