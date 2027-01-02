/-
  P070 necessity core, static UNCOMPILED. Exact finite local table plus
  the global potential argument for a native cubic incidence label system.
  The separate partition-to-label extraction is proved on paper, not here.
-/
import ConnectedSixFinal
import Mathlib.Data.Fintype.BigOperators

namespace ConnectedSix
open scoped BigOperators
universe u

def localHeight (i : Fin 22) : ℕ :=
  ![1,2,2,4,3,3,4,3,3,5,1,2,2,4,3,3,4,3,3,5,0,6] i

theorem localHeight_touch : ∀ i j : Fin 22, Touch i j →
    localHeight i≤localHeight j+1 ∧ localHeight j≤localHeight i+1 := by decide

theorem localHeight_le : ∀ i : Fin 22, localHeight i≤6 := by decide

theorem localHeight_left : localHeight 20=0 := rfl
theorem localHeight_right : localHeight 21=6 := rfl

theorem attachment_internal_touch_left : ∀ i : Fin 22, i.val<20 →
    (Touch 20 i ↔ i=0 ∨ i=10) := by decide

theorem attachment_internal_touch_right : ∀ i : Fin 22, i.val<20 →
    (Touch 21 i ↔ i=9 ∨ i=19) := by decide

theorem cross_branch_touch : ∀ i j : Fin 22,
    i.val<10 → 10≤j.val → j.val<20 →
      (Touch i j ↔ (i=0 ∧ j=10) ∨ (i=9 ∧ j=19)) := by decide

/-- Literal allowed pairs of terminal-internal fragment sizes;
    precisely the five cases in Barát et al. Lemma 6.1. -/
def AllowedPair (a b : Fin 6) : Prop :=
  (a=0 ∧ b=2) ∨ (a=2 ∧ b=0) ∨ (a=3 ∧ b=5) ∨
    (a=5 ∧ b=3) ∨ (a=4 ∧ b=4)

instance : DecidableRel AllowedPair := by unfold AllowedPair; infer_instance

def charge (a : Fin 6) : ℤ := ![1,0,-1,-2,0,2] a

def profile (t : Fin 4) (i : Fin 3) : Fin 6 :=
  (![![0,0,3],![0,4,5],![2,2,5],![5,5,5]] : Fin 4 → Fin 3 → Fin 6) t i

def typeCharge (t : Fin 4) : ℤ := ![0,3,0,6] t

def typeColor (t : Fin 4) : Fin 2 := if t=0 then 0 else 1

theorem allowed_pair_cancel : ∀ a b : Fin 6, AllowedPair a b →
    charge a+charge b=0 := by decide

theorem profile_charge : ∀ t : Fin 4,
    (∑ i : Fin 3, charge (profile t i))=typeCharge t := by decide

theorem type_charge_nonneg : ∀ t : Fin 4, 0≤typeCharge t := by decide

theorem zero_type_color_cross : ∀ (t s : Fin 4) (i j : Fin 3),
    typeCharge t=0 → typeCharge s=0 → AllowedPair (profile t i) (profile s j) →
    typeColor t≠typeColor s := by decide

theorem mod_pair_cases : ∀ a b : Fin 6,
    (a.val+b.val)%6=2 → ¬ (a=1 ∧ b=1) → AllowedPair a b := by decide

variable {V : Type u} (S : SimpleGraph V)

abbrev DirectedPort := Σ v : V, S.neighborSet v

def portSwap : DirectedPort S ≃ DirectedPort S where
  toFun d := ⟨d.2.val,⟨d.1,d.2.property.symm⟩⟩
  invFun d := ⟨d.2.val,⟨d.1,d.2.property.symm⟩⟩
  left_inv := by rintro ⟨v,w⟩; rfl
  right_inv := by rintro ⟨v,w⟩; rfl

/-- Given the literal extracted local label constraints, the finite native
    skeleton is actually bipartite. This is NOT yet extraction from a partition. -/
theorem label_system_bipartite [Fintype V] [DecidableRel S.Adj]
    (label : ∀ v, S.neighborSet v → Fin 6)
    (slot : ∀ v, Fin 3 ≃ S.neighborSet v) (typ : V→Fin 4)
    (hprofile : ∀ v i, label v (slot v i)=profile (typ v) i)
    (hpair : ∀ v w (h : S.Adj v w),
      AllowedPair (label v ⟨w,h⟩) (label w ⟨v,h.symm⟩)) :
    S.IsBipartite := by
  classical
  let g (d : DirectedPort S) : ℤ := charge (label d.1 d.2)
  have hneg (d : DirectedPort S) : g (portSwap S d)= -g d := by
    have h := allowed_pair_cancel _ _ (hpair d.1 d.2.val d.2.property)
    change g d+g (portSwap S d)=0 at h
    omega
  have hsum := (portSwap S).sum_comp g
  simp_rw [hneg,Finset.sum_neg_distrib] at hsum
  have hz : (∑ d : DirectedPort S, g d)=0 := by omega
  have hv (v : V) : (∑ w : S.neighborSet v, charge (label v w))=typeCharge (typ v) := by
    rw [← (slot v).sum_comp (fun w => charge (label v w))]
    simp_rw [hprofile]
    exact profile_charge (typ v)
  rw [Fintype.sum_sigma] at hz
  change (∑ v : V, ∑ w : S.neighborSet v, charge (label v w))=0 at hz
  simp_rw [hv] at hz
  have hzero (v : V) : typeCharge (typ v)=0 := by
    have hle : typeCharge (typ v)≤∑ w : V, typeCharge (typ w) :=
      Finset.single_le_sum (f:=fun w => typeCharge (typ w))
        (fun w _ => type_charge_nonneg (typ w)) (Finset.mem_univ v)
    have hnon := type_charge_nonneg (typ v)
    omega
  refine ⟨fun v => typeColor (typ v),fun {v w} h => ?_⟩
  let i := (slot v).symm ⟨w,h⟩
  let j := (slot w).symm ⟨v,h.symm⟩
  have hi : label v ⟨w,h⟩=profile (typ v) i := by
    simpa [i] using hprofile v i
  have hj : label w ⟨v,h.symm⟩=profile (typ w) j := by
    simpa [j] using hprofile w j
  apply zero_type_color_cross _ _ i j (hzero v) (hzero w)
  simpa only [← hi,← hj] using hpair v w h

-- #print axioms localHeight_touch
-- #print axioms cross_branch_touch
-- #print axioms profile_charge
-- #print axioms mod_pair_cases
-- #print axioms label_system_bipartite

end ConnectedSix
