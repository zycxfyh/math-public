import ProfileSparseCutTerminal
import IndependentCutDefectAudit

open scoped BigOperators Classical
open SimpleGraph
namespace SparsePartition.RealPower
noncomputable section

/-- The previous actual no-triangle control is also native CliqueFree 3. -/
lemma sparsePos_triangle_free : defectPosGraph.CliqueFree 3 := by
  intro t ht
  obtain ⟨x,y,z,hxy,hxz,hyz,_⟩:=SimpleGraph.is3Clique_iff.mp ht
  exact defectPos_no_triangle x y z hxy hyz hxz.symm

theorem sparsePos_actual_cover :
    ∃ S : Finset (Fin 3 ⊕ Fin 15),
      S.card≤6 ∧ ∀ x y,(defectPosGraph\completeBipartiteGraph (Fin 3) (Fin 15)).Adj x y→
        x∈S ∨ y∈S := by
  simpa [defectPos_missing] using cutInner_small_cover defectPosGraph sparsePos_triangle_free

/-- Fixed cut countercontrol: the graph itself is complete bipartite on
a DIFFERENT cut. A center on the wrong side has three own neighbors and
zero cross neighbors. D=2 but sqrt(D)<3. -/
def sparseNegColor : Fin 4 ⊕ Fin 2→Bool
  | .inl x => if x=0 then true else false
  | .inr _ => true
def sparseNegGraph : SimpleGraph (Fin 4 ⊕ Fin 2) where
  Adj x y:=sparseNegColor x≠sparseNegColor y
  symm.symm := fun _ _ h=>h.symm
  loopless.irrefl := fun _ h=>h rfl

lemma sparseNeg_triangle_free : sparseNegGraph.CliqueFree 3 := by
  intro t ht
  obtain ⟨x,y,z,hxy,hxz,hyz,_⟩:=SimpleGraph.is3Clique_iff.mp ht
  change sparseNegColor x≠sparseNegColor y at hxy
  change sparseNegColor x≠sparseNegColor z at hxz
  change sparseNegColor y≠sparseNegColor z at hyz
  cases hx:sparseNegColor x <;> cases hy:sparseNegColor y <;>
    cases hz:sparseNegColor z <;> simp_all

lemma sparseNeg_missing : (cutMissingPairs sparseNegGraph).card=2 := by
  let e : Fin 2↪ Fin 4×Fin 2:=⟨fun y=>(0,y),fun _ _ h=>congrArg Prod.snd h⟩
  have h : cutMissingPairs sparseNegGraph=(Finset.univ : Finset (Fin 2)).map e := by
    ext uv
    rcases uv with ⟨u,v⟩
    constructor
    · intro hm
      have hu : u=0 := by simpa [cutMissingPairs,sparseNegGraph,sparseNegColor] using hm
      subst u
      exact Finset.mem_map.mpr ⟨v,Finset.mem_univ _,rfl⟩
    · intro hm
      obtain ⟨w,_,he⟩ := Finset.mem_map.mp hm
      change (0,w)=(u,v) at he
      cases he
      simp [cutMissingPairs,sparseNegGraph,sparseNegColor]
  rw [h,Finset.card_map]
  simp

lemma sparseNeg_own_degree :
    (sparseNegGraph\completeBipartiteGraph (Fin 4) (Fin 2)).degree (.inl 0)=3 := by
  rw [cutInner_degree_left]
  have h : cutNbrLeft sparseNegGraph (.inl 0)=(Finset.univ : Finset (Fin 4)).erase 0 := by
    ext x
    by_cases hx : x=0 <;> simp [cutNbrLeft,sparseNegGraph,sparseNegColor,hx]
  rw [h,Finset.card_erase_of_mem (Finset.mem_univ _)]
  simp

lemma sparseNeg_cross_degree :
    (sparseNegGraph⊓completeBipartiteGraph (Fin 4) (Fin 2)).degree (.inl 0)=0 := by
  rw [cutCross_degree_left]
  simp [cutNbrRight,sparseNegGraph,sparseNegColor]

theorem sparseNeg_local_guard_essential :
    sparseNegGraph.CliqueFree 3 ∧ (cutMissingPairs sparseNegGraph).card<(1+1)^2 ∧
      ¬CutLocallyMaximal sparseNegGraph ∧
      ¬∀ v,(sparseNegGraph\completeBipartiteGraph (Fin 4) (Fin 2)).degree v≤1 := by
  refine ⟨sparseNeg_triangle_free,by rw [sparseNeg_missing]; decide,?_,?_⟩
  · intro h
    have hh:=h (.inl 0)
    rw [sparseNeg_own_degree,sparseNeg_cross_degree] at hh
    omega
  · intro h
    have hh:=h (.inl 0)
    rw [sparseNeg_own_degree] at hh
    omega

/-- Arithmetic comparison of the new sufficient integer gate and
the earlier factor-two estimate, for the stated input values only. -/
theorem sparseGate_arithmetic :
    (9:ℕ)<(3+1)^2 ∧ 3*(9/9+9/201 : ℕ)=3 ∧
    (3:ℝ)*210<1225 ∧ ¬ 2*(3:ℝ)*210<1225 ∧ (3:ℝ)<9*1225/(201*9) := by
  norm_num

#print axioms cutInner_small_cover
#print axioms cutInner_edges_floor
#print axioms cutOwn_degree_cap
#print axioms cutLocal_edges_factor_one
#print axioms finite_sparse_cut_floor_exclusion
#print axioms finite_sparse_cut_factor_one_exclusion
#print axioms cutZero_complete
#print axioms sparsePos_actual_cover
#print axioms sparseNeg_local_guard_essential
#print axioms sparseGate_arithmetic
end
end SparsePartition.RealPower
