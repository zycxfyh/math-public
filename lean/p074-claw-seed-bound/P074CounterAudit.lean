/- New independent P074 controls, UNCOMPILED.
   Concrete omitted reverse edge breaks original forbidden-pair property;
   Integer-flow controls are a separate independent module. -/
import P074TruncatedCounter
import P074TriangleObstructionBound
namespace P074
open Finset SimpleGraph
open scoped BigOperators

def truncReverseA : TruncatedV := ⟨(1,0),by decide⟩
def truncWrongB : TruncatedV := ⟨(1,2),by decide⟩

theorem trunc_good_reverse : truncGraph.Adj truncA truncReverseA := by decide +kernel
theorem trunc_wrong_nonedge : ¬truncGraph.Adj truncA truncWrongB := by decide +kernel

def omittedPair (x y : TruncatedV) : Prop :=
  (x=truncA ∧ y=truncReverseA) ∨ (x=truncReverseA ∧ y=truncA)

instance : DecidableRel omittedPair := fun x y=>by
  unfold omittedPair
  infer_instance

def truncMissingReverse : SimpleGraph TruncatedV where
  Adj x y := truncGraph.Adj x y ∧ ¬omittedPair x y
  symm.symm := by
    intro x y h
    refine ⟨h.1.symm,?_⟩
    intro hm
    exact h.2 (hm.elim (fun hy=>Or.inr ⟨hy.2,hy.1⟩)
      (fun hy=>Or.inl ⟨hy.2,hy.1⟩))
  loopless.irrefl := fun x h=>truncGraph.loopless.irrefl x h.1

instance : DecidableRel truncMissingReverse.Adj := fun x y=>by
  change Decidable (truncGraph.Adj x y ∧ ¬omittedPair x y)
  infer_instance

theorem trunc_removed_degree : truncMissingReverse.degree truncA=2 := by decide +kernel

theorem trunc_row_clique (i : Fin 4) : truncGraph.IsNClique 3 (truncRow i) := by
  refine ⟨?_,trunc_row_card i⟩
  intro x hx y hy hxy
  have hx' := (Finset.mem_filter.mp (show x∈truncRow i from hx)).2
  have hy' := (Finset.mem_filter.mp (show y∈truncRow i from hy)).2
  exact ⟨hxy,Or.inl (hx'.trans hy'.symm)⟩

theorem trunc_missing_row_clique (i : Fin 4) : truncMissingReverse.IsNClique 3 (truncRow i) := by
  refine ⟨?_,trunc_row_card i⟩
  intro x hx y hy hxy
  have hx' := (Finset.mem_filter.mp (show x∈truncRow i from hx)).2
  have hy' := (Finset.mem_filter.mp (show y∈truncRow i from hy)).2
  refine ⟨(trunc_row_clique i).isClique hx hy hxy,?_⟩
  intro hm
  have hrow : x.val.1=y.val.1 := hx'.trans hy'.symm
  rcases hm with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact (by decide : truncA.val.1≠truncReverseA.val.1) hrow
  · exact (by decide : truncReverseA.val.1≠truncA.val.1) hrow

theorem trunc_missing_reverse_two_triangles : ¬NoTwoTriangles truncMissingReverse := by
  intro h
  have hd : Disjoint (truncRow 0) (truncRow 1) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    have h0 := (Finset.mem_filter.mp hx).2
    have h1 := (Finset.mem_filter.mp hy).2
    exact (by decide : (0:Fin 4)≠1) (h0.symm.trans h1)
  obtain ⟨x,hx,y,hy,he⟩ := h (truncRow 0) (truncRow 1)
    (trunc_missing_row_clique 0) (trunc_missing_row_clique 1) hd
  have h0 := (Finset.mem_filter.mp hx).2
  have h1 := (Finset.mem_filter.mp hy).2
  rcases he.1.2 with hrow|hrev
  · exact (by decide : (0:Fin 4)≠1) (h0.symm.trans (hrow.trans h1))
  · have hxA : x=truncA := Subtype.ext (Prod.ext h0 (hrev.2.trans h1))
    have hyA : y=truncReverseA := Subtype.ext (Prod.ext h1 (hrev.1.symm.trans h0))
    exact he.2 (Or.inl ⟨hxA,hyA⟩)

/-- Concrete sharp control uses the actual abstract upper theorem,
   not the old full graph oracle or a fabricated adjacency table. -/
theorem trunc_degree_three_triangle_control :
    ∃ T : Finset TruncatedV,truncGraph.IsNClique 3 T ∧
      (∀ t∈T,truncGraph.degree t=3) ∧ Fintype.card TruncatedV=12 :=
  ⟨truncRow 0,trunc_row_clique 0,fun t _=>trunc_degree t,trunc_order⟩

example : Fintype.card TruncatedV≤12 := by
  apply degree_three_triangle_order_le12 truncGraph trunc_no_claw trunc_no_two_triangles
    ?_ (truncRow 0) (trunc_row_clique 0) ?_
  · intro v
    rw [←SimpleGraph.ncard_neighborSet]
    have h := trunc_degree v
    rw [←SimpleGraph.ncard_neighborSet] at h
    omega
  · intro v _
    rw [←SimpleGraph.ncard_neighborSet]
    have h := trunc_degree v
    rw [←SimpleGraph.ncard_neighborSet] at h
    exact h

#print axioms degree_three_triangle_no_zero_flow
#print axioms degree_three_triangle_order_le12
#print axioms trunc_has_all_original_hypotheses
#print axioms trunc_removed_degree
#print axioms trunc_missing_reverse_two_triangles
#print axioms trunc_degree_three_triangle_control
end P074
