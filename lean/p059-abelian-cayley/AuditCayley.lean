import CayleySplitting
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.ZMod.Basic
open scoped Pointwise
open Finset
namespace AbelianCayleyBound
variable {G:Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]

def originalGraph (D:Finset G) (h0:0∉D) (hs:∀ x∈D,-x∈D) : SimpleGraph G where
  Adj x y := y-x∈D
  symm := by
    constructor
    intro x y h
    have H:=hs _ h
    rwa [neg_sub] at H
  loopless := by
    constructor
    intro x h
    exact h0 (by simpa using h)

instance (D:Finset G) (h0:0∉D) (hs:∀ x∈D,-x∈D) :
    DecidableRel (originalGraph D h0 hs).Adj := fun _ _=>inferInstanceAs (Decidable (_∈D))

theorem original_degree (D:Finset G) (h0:0∉D) (hs:∀ x∈D,-x∈D) (x:G) :
    (originalGraph D h0 hs).degree x=D.card := by
  unfold SimpleGraph.degree
  have H:(originalGraph D h0 hs).neighborFinset x=x+ᵥD:=by
    ext y
    rw [SimpleGraph.mem_neighborFinset]
    change y-x∈D↔ y∈x+ᵥD
    constructor
    · intro h
      exact mem_vadd_finset.mpr ⟨y-x,h,by change x+(y-x)=y; abel⟩
    · intro h
      obtain ⟨z,hz,rfl⟩:=mem_vadd_finset.mp h
      change x+z-x∈D
      simpa using hz
  rw [H,card_vadd_finset]

theorem strict_steps (n d l:Nat) (hd:0<d) (hn:0<n) (hl:l≤steps n d) :
    l*d<3*n := by
  have H:=Nat.div_mul_le_self (3*n-1) d
  have H1:=Nat.mul_le_mul_right d hl
  unfold steps at H1
  omega

theorem original_graph_orientation (D:Finset G) (h0:0∉D)
    (hs:∀ x∈D,-x∈D) (hi:∀ x∈D,x≠-x)
    (hgen:AddSubgroup.closure (↑D:Set G)=⊤) :
    ∃ A:Finset G,
      (∀ x y, ((originalGraph D h0 hs).Adj x y ↔ Arrow A x y ∨ Arrow A y x) ∧
        ¬(Arrow A x y ∧ Arrow A y x)) ∧
      ∀ x y,∃ l,Walk A x y l ∧ l*((originalGraph D h0 hs).degree x+1)<3*Fintype.card G := by
  obtain ⟨A,hA,hreach⟩:=no_involution_cayley D h0 hs hi hgen
  refine ⟨A,hA,?_⟩
  intro x y
  obtain ⟨l,hl,hw⟩:=hreach x y
  refine ⟨l,hw,?_⟩
  rw [original_degree]
  exact strict_steps _ _ _ (by omega) (Fintype.card_pos_iff.mpr ⟨0⟩) hl

-- Small exact controls, not the universal proof.
theorem five_cycle_exact_reach :
    reach ({0,1}:Finset (ZMod 5)) 4=univ ∧ reach ({0,1}:Finset (ZMod 5)) 3≠univ := by decide

theorem disconnected_control : reach ({0}:Finset (ZMod 5)) 10≠univ := by decide

theorem involution_control :
    ¬ (∀ x y:ZMod 2, ¬ (Arrow ({0,1}:Finset (ZMod 2)) x y ∧ Arrow ({0,1}:Finset (ZMod 2)) y x)) := by
  intro h
  apply h 0 1
  unfold Arrow
  decide

#check @original_graph_orientation
#check @cayley_orientation_strict
#check @reach_full_strict
#print axioms Cslib.Combinatorics.Additive.kneser_sum_finset_le
#print axioms reach_full_strict
#print axioms cayley_orientation_strict
#print axioms no_involution_cayley
#print axioms original_degree
#print axioms original_graph_orientation
#print axioms five_cycle_exact_reach
#print axioms disconnected_control
#print axioms involution_control
end AbelianCayleyBound
