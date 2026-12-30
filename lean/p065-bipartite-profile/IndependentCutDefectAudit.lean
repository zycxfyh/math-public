import ProfileCutDefectNative

open scoped BigOperators Classical
open SimpleGraph
namespace SparsePartition.RealPower
noncomputable section

/-- Test-only finite fiber cardinal adapter with no external oracle. -/
private lemma control_fiber_card {V C : Type*} [Fintype V] [DecidableEq C]
    (q : V→C) (i : C) :
    fiberCount q i=(Finset.univ.filter (fun v=>q v=i)).card := by
  let T:Finset V:=Finset.univ.filter (fun v=>q v=i)
  let e : Fiber q i≃T :=
    { toFun:=fun v=>⟨v.val,Finset.mem_filter.mpr ⟨Finset.mem_univ _,v.property⟩⟩
      invFun:=fun v=>⟨v.val,(Finset.mem_filter.mp v.property).2⟩
      left_inv:=by intro; rfl
      right_inv:=by intro; rfl }
  change Fintype.card (Fiber q i)=T.card
  rw [←Fintype.card_coe T]
  exact Fintype.card_congr e

def defectPosCross (x : Fin 3) (y : Fin 15) : Prop :=
  x=2 ∨ (x=0 ∧ y=0) ∨ (x=1 ∧ y≠0)
def defectPosAdj : Fin 3 ⊕ Fin 15→Fin 3 ⊕ Fin 15→Prop
  | .inl x,.inl y => (x=0 ∧ y=1) ∨ (x=1 ∧ y=0)
  | .inl x,.inr y => defectPosCross x y
  | .inr y,.inl x => defectPosCross x y
  | .inr _,.inr _ => False
def defectPosGraph : SimpleGraph (Fin 3 ⊕ Fin 15) where
  Adj:=defectPosAdj
  symm.symm := by
    intro x y h
    cases x <;> cases y <;> simp [defectPosAdj] at h ⊢ <;> tauto
  loopless.irrefl:=by
    intro x
    cases x <;> simp [defectPosAdj] <;> grind

/-- Explicit five-cycle precludes a proper two-coloring. -/
theorem defectPos_no_two_color :
    ¬∃ c : Fin 3 ⊕ Fin 15→Bool,∀ x y,defectPosGraph.Adj x y→c x≠c y := by
  rintro ⟨c,h⟩
  have h0 := h (.inl 0) (.inr 0) (by simp [defectPosGraph,defectPosAdj,defectPosCross])
  have h1 := h (.inr 0) (.inl 2) (by simp [defectPosGraph,defectPosAdj,defectPosCross])
  have h2 := h (.inl 2) (.inr 1) (by simp [defectPosGraph,defectPosAdj,defectPosCross])
  have h3 := h (.inr 1) (.inl 1) (by simp [defectPosGraph,defectPosAdj,defectPosCross])
  have h4 := h (.inl 1) (.inl 0) (by simp [defectPosGraph,defectPosAdj])
  cases hA:c (.inl 0) <;> cases hB:c (.inr 0) <;> cases hC:c (.inl 2) <;>
    cases hD:c (.inr 1) <;> cases hE:c (.inl 1) <;> simp_all

theorem defectPos_no_triangle (x y z : Fin 3 ⊕ Fin 15)
    (hxy : defectPosGraph.Adj x y) (hyz : defectPosGraph.Adj y z) :
    ¬defectPosGraph.Adj z x := by
  cases x <;> cases y <;> cases z <;>
    simp [defectPosGraph,defectPosAdj,defectPosCross] at * <;> grind

/-- Exact missing cross count, explicit finite pair predicate. -/
theorem defectPos_missing : (cutMissingPairs defectPosGraph).card=15 := by
  let S : Finset (Fin 3×Fin 15):=Finset.univ.filter
    (fun uv=>(uv.1=0 ∧ uv.2≠0) ∨ (uv.1=1 ∧ uv.2=0))
  have he : cutMissingPairs defectPosGraph=S := by
    ext uv
    rcases uv with ⟨u,v⟩
    fin_cases u <;> simp [S,cutMissingPairs,defectPosGraph,defectPosAdj,defectPosCross]
  rw [he]
  decide

theorem defectPos_internal :
    (defectPosGraph\completeBipartiteGraph (Fin 3) (Fin 15)).edgeSet.ncard=1 := by
  have he : (defectPosGraph\completeBipartiteGraph (Fin 3) (Fin 15)).edgeSet=
      {s((.inl 0 : Fin 3 ⊕ Fin 15),.inl 1)} := by
    refine Set.ext (Sym2.ind (fun x y=>?_))
    cases x <;> cases y <;>
      simp [defectPosGraph,defectPosAdj,completeBipartiteGraph,Sym2.eq_iff] <;> tauto
  rw [he]
  simp

def defectPosQ : Fin 3 ⊕ Fin 15→Fin 3
  | .inl _ => 0
  | .inr y => ⟨(y.val+3)/6,by omega⟩

lemma defectPos_left (i : Fin 3) :
    leftCount defectPosQ i=(if i=0 then 3 else 0) := by
  unfold leftCount
  rw [control_fiber_card]
  fin_cases i <;> decide
lemma defectPos_right (i : Fin 3) :
    rightCount defectPosQ i=(if i=0 then 3 else 6) := by
  unfold rightCount
  rw [control_fiber_card]
  fin_cases i <;> decide

theorem defectPos_balanced : balanced 6 defectPosQ := by
  intro i
  rw [part_counts,defectPos_left,defectPos_right]
  split <;> omega

theorem defectPos_complete_cost :
    graphCost 1 (completeBipartiteGraph (Fin 3) (Fin 15)) defectPosQ=9 := by
  simp only [graphCost,Real.rpow_one,complete_part_edges,defectPos_left,defectPos_right]
  norm_num [Fin.sum_univ_succ]

/-- Strict result in an actual triangle-free graph with a five-cycle.
The bound is not asserted to be its minimum. -/
theorem defectPos_exists :
    ∃ q : Fin 3 ⊕ Fin 15→Fin 3,balanced 6 q ∧ graphCost 1 defectPosGraph q≤7 := by
  obtain ⟨s,hs,hcost⟩:=finite_cut_defect_bound (by norm_num : (1:ℝ)≤1)
    (by decide : 0<3) (by decide : 0<15) defectPosGraph defectPosQ defectPos_balanced
  rw [defectPos_missing,defectPos_internal,defectPos_complete_cost] at hcost
  norm_num at hcost
  exact ⟨cutRotate defectPosQ s,hs,hcost⟩

/-- Negative control: a complete six-vertex graph minus ONE cross pair.
The unbounded same-shore term cannot be silently dropped. -/
def defectNegEdge : SimpleGraph (Fin 3 ⊕ Fin 3) :=
  SimpleGraph.fromRel (fun x y=>x=.inl 0 ∧ y=.inr 0)
def defectNegGraph : SimpleGraph (Fin 3 ⊕ Fin 3) := ⊤\defectNegEdge

theorem defectNeg_missing : (cutMissingPairs defectNegGraph).card=1 := by
  have he : cutMissingPairs defectNegGraph={(0,0)} := by
    ext uv
    rcases uv with ⟨u,v⟩
    simp [cutMissingPairs,defectNegGraph,defectNegEdge]
  rw [he]
  simp

lemma defectNeg_single_edge : defectNegEdge.edgeSet.ncard=1 := by
  have he : defectNegEdge.edgeSet={s((.inl 0 : Fin 3 ⊕ Fin 3),.inr 0)} := by
    refine Set.ext (Sym2.ind (fun x y=>?_))
    cases x <;> cases y <;> simp [defectNegEdge,Sym2.eq_iff] <;> tauto
  rw [he]
  simp

lemma defectNeg_complete_part (q : Fin 3 ⊕ Fin 3→Fin 3)
    (hq : balanced 2 q) (i : Fin 3) :
    partEdges (⊤ : SimpleGraph (Fin 3 ⊕ Fin 3)) q i=1 := by
  have he : (⊤ : SimpleGraph (Fin 3 ⊕ Fin 3)).induce {v | q v=i}=⊤ := by
    ext x y
    simp [SimpleGraph.induce_adj,Subtype.ext_iff]
  unfold partEdges
  rw [he]
  have h := SimpleGraph.card_edgeFinset_top_eq_card_choose_two (V:=Fiber q i)
  simp only [SimpleGraph.edgeFinset,←Set.ncard_eq_toFinset_card'] at h
  calc
    _ = (fiberCount q i).choose 2 := h
    _ = 1 := by rw [hq i]; decide

theorem defectNeg_every_partition (q : Fin 3 ⊕ Fin 3→Fin 3) (hq : balanced 2 q) :
    2≤graphCost 1 defectNegGraph q := by
  have hE:=cutPart_sum_le_edges defectNegEdge q
  rw [defectNeg_single_edge] at hE
  have hbal (i : Fin 3) :
      partEdges defectNegGraph q i+partEdges defectNegEdge q i=1 := by
    have h := cutPart_edge_balance defectNegGraph ⊤ q i
    have he : (⊤ : SimpleGraph (Fin 3 ⊕ Fin 3))\defectNegGraph=defectNegEdge := by
      simp [defectNegGraph]
    have hb : defectNegGraph\(⊤ : SimpleGraph (Fin 3 ⊕ Fin 3))=⊥ := by simp
    have hz : partEdges (⊥ : SimpleGraph (Fin 3 ⊕ Fin 3)) q i=0 := by
      simp [partEdges]
    rw [he,hb,defectNeg_complete_part q hq,hz,Nat.add_zero] at h
    exact h
  have hsum : (∑ i, partEdges defectNegGraph q i)+(∑ i,partEdges defectNegEdge q i)=3 := by
    rw [←Finset.sum_add_distrib]
    simp [hbal]
  have hl : 2≤∑ i,partEdges defectNegGraph q i := by omega
  unfold graphCost
  simp only [Real.rpow_one]
  exact_mod_cast hl

def defectNegQ : Fin 3 ⊕ Fin 3→Fin 3
  | .inl x => if x=2 then 1 else 0
  | .inr y => if y=0 then 1 else 2
theorem defectNeg_reference :
    balanced 2 defectNegQ ∧
      graphCost 1 (completeBipartiteGraph (Fin 3) (Fin 3)) defectNegQ=1 := by
  have hL (i : Fin 3) : leftCount defectNegQ i=(if i=0 then 2 else if i=1 then 1 else 0) := by
    unfold leftCount; rw [control_fiber_card]; fin_cases i <;> decide
  have hR (i : Fin 3) : rightCount defectNegQ i=(if i=0 then 0 else if i=1 then 1 else 2) := by
    unfold rightCount; rw [control_fiber_card]; fin_cases i <;> decide
  constructor
  · intro i
    rw [part_counts,hL,hR]
    by_cases hi : i=0 <;> by_cases hj : i=1 <;> simp [hi,hj]
  · simp only [graphCost,Real.rpow_one,complete_part_edges,hL,hR]
    norm_num [Fin.sum_univ_succ]

#print axioms finite_cut_defect_bound
#print axioms finite_cut_defect_strict
#print axioms finite_cut_defect_below_bipartite_max
#print axioms defectPos_no_two_color
#print axioms defectPos_no_triangle
#print axioms defectPos_missing
#print axioms defectPos_internal
#print axioms defectPos_exists
#print axioms defectNeg_missing
#print axioms defectNeg_every_partition
#print axioms defectNeg_reference

end
end SparsePartition.RealPower
