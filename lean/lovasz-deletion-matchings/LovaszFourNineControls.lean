import LovaszFourNineSorted

/- Independent real-graph controls for the compact CNF.
Use a nine-vertex four-arm tree with four distinct leaf deletions:
it is genuinely admissible and edge-minimal, but NOT a bad graph
(only one high vertex). Thus its actual valuation must satisfy the
individual feasibility/minimality gates and fail highTotal. This
is not a second n9 graph census or a claimed counterexample.
Uncompiled candidate. -/
namespace LovaszMin.FourNineControls
open FourNineReduction FourNineCNF
open Classical
noncomputable section

def mid9 (i : Test) : W := ⟨i.val+4,by omega⟩
def center : W := 8
def starAdj (u v : W) : Bool :=
  decide ((u.val<4 ∧ v.val=u.val+4) ∨ (v.val<4 ∧ u.val=v.val+4) ∨
    (4≤u.val ∧ u.val<8 ∧ v=center) ∨ (4≤v.val ∧ v.val<8 ∧ u=center))

def star9 : Graph 9 := ⟨starAdj,by decide +kernel,by decide +kernel⟩

def starMate (i : Test) (u : W) : W :=
  if u=root9 i then u else
  if u=center then mid9 i else
  if h : u.val<4 then ⟨u.val+4,by omega⟩ else
  if u=mid9 i then center else ⟨u.val-4,by omega⟩

private theorem star_match_check : ∀ i : Test,
    (∀ v : W,fixed9 i=some v→starMate i v=v) ∧
    (∀ v : W,fixed9 i≠some v→fixed9 i≠some (starMate i v) ∧
      starMate i (starMate i v)=v ∧ star9.adj v (starMate i v)=true) :=
  by decide +kernel

theorem star_admissible : AdmissibleT star9 fixed9 := fun i=>⟨starMate i,star_match_check i⟩

private theorem leaf_neigh : ∀ (i : Test) (v : W),
    star9.adj (root9 i) v=true ↔ v=mid9 i := by decide +kernel
private theorem center_neigh : ∀ v : W,
    star9.adj center v=true ↔ ∃ i : Test,v=mid9 i := by decide +kernel
private theorem roots_ne_center : ∀ i : Test,root9 i≠center := by decide +kernel
private theorem arms_distinct : ∀ i j : Test, root9 i≠mid9 j := by decide +kernel
private theorem edge_cases : ∀ u v : W,star9.adj u v=true →
    ∃ i : Test, (u=root9 i∧v=mid9 i) ∨ (v=root9 i∧u=mid9 i) ∨
      (u=center∧v=mid9 i) ∨ (v=center∧u=mid9 i) := by decide +kernel

theorem leaf_used {i j : Test} (hij : i≠j) {m : W→W}
    (hm : Matching star9 (fixed9 j) m) : m (root9 i)=mid9 i := by
  have hd : fixed9 j≠some (root9 i) := by
    intro he
    exact hij (root9_injective (Option.some.inj he).symm)
  exact (leaf_neigh i _).mp (hm.2 (root9 i) hd).2.2

theorem center_used {i : Test} {m : W→W}
    (hm : Matching star9 (fixed9 i) m) : m center=mid9 i := by
  have hd : fixed9 i≠some center := fun h=>roots_ne_center i (Option.some.inj h)
  obtain ⟨j,hj⟩ := (center_neigh _).mp (hm.2 center hd).2.2
  by_cases h : j=i
  · simpa [h] using hj
  · have hp := leaf_used h hm
    have hi := BasisCatalog.mate_involution hm center
    have hi' := BasisCatalog.mate_involution hm (root9 j)
    rw [hj] at hi
    rw [hp] at hi'
    exact False.elim (roots_ne_center j (hi'.symm.trans hi))

theorem leaf_forced {i j : Test} (hij : i≠j) (rev : Bool) :
    ¬ Perfect (if rev then removeEdge star9 (mid9 i) (root9 i)
                       else removeEdge star9 (root9 i) (mid9 i)) (fixed9 j) := by
  cases rev
  all_goals
    intro h
    obtain ⟨m,hm⟩ := h
    have ho := matching_remove_original hm
    have hl := leaf_used hij ho
    have hd : fixed9 j≠some (root9 i) :=
      fun he=>hij (root9_injective (Option.some.inj he).symm)
    have he := (hm.2 _ hd).2.2
    simp [removeEdge,hl] at he

theorem center_forced (i : Test) (rev : Bool) :
    ¬ Perfect (if rev then removeEdge star9 (mid9 i) center
                       else removeEdge star9 center (mid9 i)) (fixed9 i) := by
  cases rev
  all_goals
    intro h
    obtain ⟨m,hm⟩ := h
    have ho := matching_remove_original hm
    have hl := center_used ho
    have hd : fixed9 i≠some center := fun h=>roots_ne_center i (Option.some.inj h)
    have he := (hm.2 _ hd).2.2
    simp [removeEdge,hl] at he

theorem star_minimal : MinimalT star9 fixed9 := by
  intro u v he
  obtain ⟨i,h⟩ := edge_cases u v he
  let j : Test := if i=0 then 1 else 0
  have hne : i≠j := by
    intro he
    by_cases hi : i=0
    · simpa [j,hi] using he
    · exact hi (by simpa [j,hi] using he)
  rcases h with h|h|h|h
  · exact ⟨j,by simpa [h.1,h.2] using leaf_forced hne false⟩
  · exact ⟨j,by simpa [h.1,h.2] using leaf_forced hne true⟩
  · exact ⟨i,by simpa [h.1,h.2] using center_forced i false⟩
  · exact ⟨i,by simpa [h.1,h.2] using center_forced i true⟩

theorem star_one_high : (High9 star9).card=1 := by decide +kernel

theorem star_real_pm_controls (i : Test) :
    ∃ k : Index, holds (valuation star9) (pos (.pm i k)) := by
  obtain ⟨k,hk⟩ := mateAt_complete (star_match_check i)
  exact ⟨k,(value_pm _ _ _).mpr (by rw [hk];exact star_match_check i)⟩

theorem star_gate_controls :
    (∀ i k,ok (valuation star9) (pmBlock i k)) ∧
    (∀ u v,ok (valuation star9) (forceBlock u v)) ∧
    (∀ v,ok (valuation star9) (highBlock v)) ∧
    (∀ v,ok (valuation star9) (capBlock v)) :=
  ⟨pmBlock_ok star9,forceBlock_ok star9 star_minimal,highBlock_ok star9,
    capBlock_ok star9 star_admissible star_minimal⟩

/-- A concrete subset clause witnesses rejection of the real but
not-bad star. A malformed total-high encoding that accepts the star
would fail this control. -/
theorem star_highTotal_rejected : ¬ok (valuation star9) highTotal := by
  intro hok
  let S : List W := [0,1,2,8]
  have hS : S∈allVertices.sublistsLen 4 := by decide +kernel
  let C : Cl := ((allVertices.filter fun x=>decide (x∉S)).map fun x=>pos (.high x))
  have hC : C∈highTotal := List.mem_map.mpr ⟨S,hS,rfl⟩
  obtain ⟨l,hl,hval⟩ := hok C hC
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hl
  have hv' : v∉S := by simpa only [decide_eq_true_eq] using (List.mem_filter.mp hv).2
  have hc : ∀ v : W, v∉S → ¬3≤degree star9 v := by decide +kernel
  exact hc v hv' ((value_high _ _).mp hval)

example : number (.edge 8 8)=80 := by rfl
example : number (.pm 0 0)=81 := by rfl
example : number (.pm 3 104)=500 := by rfl
example : number (.force 0 0 0)=501 := by rfl
example : number (.high 0)=825 := by rfl

#print axioms star_admissible
#print axioms star_minimal
#print axioms star_gate_controls
#print axioms star_highTotal_rejected
end
end LovaszMin.FourNineControls
