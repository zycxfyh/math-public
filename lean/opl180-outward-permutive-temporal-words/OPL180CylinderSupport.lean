/- Static only. Finite syntactic dependency supports for the actual synchronous
   Z-indexed CA. The union is a Finset, so paths reaching the same coordinate
   do not count that coordinate more than once. -/
import OPL180Trace
import Mathlib.Data.Finset.Union

namespace OPL180
open Finset

def runSupport (w : Nat) (r : Int) : Nat → Int → Finset Int
  | 0, i => {i}
  | t+1, i => (univ : Finset (Fin (w+1))).biUnion
      (fun j => runSupport w r t (i + offset r j))

theorem run_congr_support {w : Nat} (f : LocalRule w) (r : Int) (t : Nat)
    (x y : Config) (i : Int)
    (h : ∀ z ∈ runSupport w r t i, x z = y z) :
    run f r t x i = run f r t y i := by
  induction t generalizing i with
  | zero =>
    change x i = y i
    exact h i (by simp [runSupport])
  | succ t ih =>
    change f (fun j => run f r t x (i + offset r j)) =
      f (fun j => run f r t y (i + offset r j))
    apply congrArg f
    funext j
    apply ih
    intro z hz
    apply h z
    change z ∈ (univ : Finset (Fin (w+1))).biUnion
      (fun j => runSupport w r t (i+offset r j))
    exact mem_biUnion.mpr ⟨j,mem_univ j,hz⟩

def wordSupport (w : Nat) (i r : Int) (start n : Nat) : Finset Int :=
  (univ : Finset (Fin n)).biUnion
    (fun j => runSupport w r (start+j.val) i)

theorem run_support_mem_word {w n : Nat} (i r : Int) (start : Nat)
    (j : Fin n) {z : Int} (hz : z ∈ runSupport w r (start+j.val) i) :
    z ∈ wordSupport w i r start n := by
  exact mem_biUnion.mpr ⟨j,mem_univ j,hz⟩

theorem word_congr_support {w n : Nat} (f : LocalRule w) (i r : Int)
    (start : Nat) (x y : Config)
    (h : ∀ z ∈ wordSupport w i r start n, x z = y z) (j : Fin n) :
    run f r (start+j.val) x i = run f r (start+j.val) y i := by
  apply run_congr_support
  intro z hz
  exact h z (run_support_mem_word i r start j hz)

def pivotSet {n : Nat} (P : Fin n → Int) : Finset Int :=
  (univ : Finset (Fin n)).image P

theorem mem_pivotSet_iff {n : Nat} (P : Fin n → Int) (z : Int) :
    z ∈ pivotSet P ↔ ∃ j, P j = z := by
  simp only [pivotSet,mem_image,mem_univ,true_and]

def outsideSupport {n : Nat} (D : Finset Int) (P : Fin n → Int) : Finset Int :=
  D \ pivotSet P

theorem outside_not_pivot {n : Nat} (D : Finset Int) (P : Fin n → Int)
    {z : Int} (hz : z ∈ outsideSupport D P) : ¬ ∃ j, P j = z :=
  fun hp => (mem_sdiff.mp hz).2 ((mem_pivotSet_iff P z).mpr hp)

theorem support_subset_pivots_union {n : Nat} (D : Finset Int) (P : Fin n → Int) :
    D ⊆ pivotSet P ∪ outsideSupport D P := by
  intro z hz
  by_cases hp : z ∈ pivotSet P
  · exact mem_union.mpr (Or.inl hp)
  · exact mem_union.mpr (Or.inr (mem_sdiff.mpr ⟨hz,hp⟩))

theorem pivot_outside_disjoint {n : Nat} (D : Finset Int) (P : Fin n → Int) :
    Disjoint (pivotSet P) (outsideSupport D P) := by
  exact Finset.disjoint_left.mpr fun z hp hz => (mem_sdiff.mp hz).2 hp

def baseOn (C : Finset Int) (c : ↥C → Bool) : Config :=
  fun z => if h : z ∈ C then c ⟨z,h⟩ else false

theorem baseOn_mem (C : Finset Int) (c : ↥C → Bool) (z : ↥C) :
    baseOn C c z.val = c z := by
  simp [baseOn,z.property]

/-- The base on the finite exterior and the actual pivot bits reconstruct all
    relevant initial coordinates of an arbitrary infinite configuration. -/
theorem fill_finite_agree {n : Nat} (D : Finset Int) (P : Fin n → Int)
    (hP : Function.Injective P) (x : Config) :
    ∀ z ∈ pivotSet P ∪ outsideSupport D P,
      fill (baseOn (outsideSupport D P) (fun z => x z.val)) P
        (fun j => x (P j)) z = x z := by
  intro z hz
  rcases mem_union.mp hz with hp|hc
  · obtain ⟨j,rfl⟩ := (mem_pivotSet_iff P z).mp hp
    exact fill_at _ _ _ hP j
  · rw [fill_outside _ _ _ _ (outside_not_pivot D P hc)]
    simp [baseOn,hc]

end OPL180
