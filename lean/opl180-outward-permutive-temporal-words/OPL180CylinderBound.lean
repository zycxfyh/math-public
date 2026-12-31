/- Static only. A finite cylinder product identity suffices for the probability
   bound; no independent-function, kernel, conditional-distribution, or infinite
   product construction is used. The law is assumed on the given native Measure,
   not on an invented probability object. -/
import OPL180CylinderSupport
import OPL180ProbLimit
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace OPL180Prob
open OPL180 Finset Set MeasureTheory
open scoped ENNReal BigOperators

def cylinder {Ω : Type*} (X : Int → Ω → Bool) (S : Finset Int) (bits : Config) :
    Set Ω := {ω | ∀ z ∈ S, X z ω = bits z}

/-- Exact joint law on distinct coordinates, including the empty cylinder.
    A Finset makes the product count each physical coordinate once. -/
def CylinderLaw {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : Int → Ω → Bool) (mass : Int → Bool → ℝ≥0∞) : Prop :=
  ∀ (S : Finset Int) (bits : Config),
    μ (cylinder X S bits) = ∏ z ∈ S, mass z (bits z)

theorem cylinder_law_univ {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X : Int → Ω → Bool) (mass : Int → Bool → ℝ≥0∞)
    (hLaw : CylinderLaw μ X mass) : μ Set.univ = 1 := by
  simpa [cylinder] using hLaw ∅ (fun _ => false)

theorem cylinder_law_singleton {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X : Int → Ω → Bool) (mass : Int → Bool → ℝ≥0∞)
    (hLaw : CylinderLaw μ X mass) (z : Int) (b : Bool) :
    μ (X z ⁻¹' {b}) = mass z b := by
  have he : cylinder X {z} (fun _ => b) = X z ⁻¹' {b} := by
    ext ω
    simp [cylinder]
  simpa [he] using hLaw {z} (fun _ => b)

theorem finite_complement_mass_one (C : Finset Int) (mass : Int → Bool → ℝ≥0∞)
    (hnorm : ∀ z, (∑ b : Bool, mass z b) = 1) :
    (∑ c : ↥C → Bool, ∏ z : ↥C, mass z.val (c z)) = 1 := by
  classical
  calc
    _ = ∏ z : ↥C, ∑ b : Bool, mass z.val b :=
      (Fintype.prod_sum (fun (z : ↥C) (b : Bool) => mass z.val b)).symm
    _ = ∏ _z : ↥C, (1 : ℝ≥0∞) :=
      Finset.prod_congr rfl (fun z _ => hnorm z.val)
    _ = 1 := by simp

theorem filled_cylinder_bound {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X : Int → Ω → Bool) (mass : Int → Bool → ℝ≥0∞)
    (ρ : ℝ≥0∞) (hLaw : CylinderLaw μ X mass) (hAtom : ∀ z b, mass z b ≤ ρ)
    {n : Nat} (D : Finset Int) (P : Fin n → Int) (hP : Function.Injective P)
    (c : ↥(outsideSupport D P) → Bool) (bits : Fin n → Bool) :
    μ (cylinder X (pivotSet P ∪ outsideSupport D P)
      (fill (baseOn (outsideSupport D P) c) P bits)) ≤
      ρ ^ n * ∏ z : ↥(outsideSupport D P), mass z.val (c z) := by
  classical
  let C := outsideSupport D P
  let y : Config := fill (baseOn C c) P bits
  change μ (cylinder X (pivotSet P ∪ C) y) ≤
    ρ ^ n * ∏ z : ↥C, mass z.val (c z)
  have hp : (∏ z ∈ pivotSet P, mass z (y z)) =
      ∏ j : Fin n, mass (P j) (bits j) := by
    unfold pivotSet
    rw [Finset.prod_image hP.injOn]
    apply Finset.prod_congr rfl
    intro j _
    change mass (P j) (fill (baseOn C c) P bits (P j)) = _
    rw [fill_at _ _ _ hP]
  have hc : (∏ z ∈ C, mass z (y z)) = ∏ z : ↥C, mass z.val (c z) := by
    rw [← Finset.prod_coe_sort C (fun z => mass z (y z))]
    apply Finset.prod_congr rfl
    intro z _
    change mass z.val (fill (baseOn C c) P bits z.val) = _
    rw [fill_outside _ _ _ _ (outside_not_pivot D P z.property), baseOn_mem]
  have hpow : (∏ j : Fin n, mass (P j) (bits j)) ≤ ρ ^ n := by
    calc
      _ ≤ ∏ _j : Fin n, ρ := Finset.prod_le_prod fun j _ => hAtom (P j) (bits j)
      _ = ρ ^ n := by simp
  rw [hLaw (pivotSet P ∪ C) y, Finset.prod_union (pivot_outside_disjoint D P), hp, hc]
  exact mul_le_mul_left hpow _

noncomputable def chosenWord {w n : Nat} (f : LocalRule w) (hf : RightPermutive f)
    (i r : Int) (start : Nat) (hr : 0 < r) (base : Config)
    (target : Fin n → Bool) : Fin n → Bool :=
  Classical.choose ((temporal_trace_bijective (n:=n) f hf i r start base hr).2 target)

theorem chosen_word_spec {w n : Nat} (f : LocalRule w) (hf : RightPermutive f)
    (i r : Int) (start : Nat) (hr : 0 < r) (base : Config)
    (target : Fin n → Bool) :
    temporalTrace f i r start base (chosenWord f hf i r start hr base target) = target :=
  Classical.choose_spec ((temporal_trace_bijective (n:=n) f hf i r start base hr).2 target)

/-- Cover the target word event with one full cylinder per finite exterior
    assignment. No condition on the infinite unused complement is needed. -/
theorem finite_cylinder_word_bound {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X : Int → Ω → Bool) (mass : Int → Bool → ℝ≥0∞)
    (ρ : ℝ≥0∞) (hLaw : CylinderLaw μ X mass)
    (hnorm : ∀ z, (∑ b : Bool, mass z b) = 1)
    (hAtom : ∀ z b, mass z b ≤ ρ)
    {w n : Nat} (f : LocalRule w) (hf : RightPermutive f)
    (i r : Int) (start : Nat) (hr : 0 < r) (target : Fin n → Bool) :
    μ (wordEvent (fun t ω => run f r t (fun z => X z ω) i) start n target) ≤ ρ ^ n := by
  classical
  let D := wordSupport w i r start n
  let P : Fin n → Int := pivot i r start
  let C := outsideSupport D P
  have hP : Function.Injective P := (pivot_strict i r start n hr).injective
  let W : (↥C → Bool) → (Fin n → Bool) :=
    fun c => chosenWord f hf i r start hr (baseOn C c) target
  let A : (↥C → Bool) → Set Ω :=
    fun c => cylinder X (pivotSet P ∪ C) (fill (baseOn C c) P (W c))
  have hsub : wordEvent (fun t ω => run f r t (fun z => X z ω) i) start n target ⊆
      ⋃ c : ↥C → Bool, A c := by
    intro ω hω
    let x : Config := fun z => X z ω
    let c : ↥C → Bool := fun z => x z.val
    let bits : Fin n → Bool := fun j => x (P j)
    have hagree : ∀ z ∈ pivotSet P ∪ C, fill (baseOn C c) P bits z = x z :=
      fill_finite_agree D P hP x
    have hD : ∀ z ∈ D, fill (baseOn C c) P bits z = x z :=
      fun z hz => hagree z (support_subset_pivots_union D P hz)
    have ht : temporalTrace f i r start (baseOn C c) bits = target := by
      funext j
      change run f r (start+j.val) (fill (baseOn C c) P bits) i = target j
      exact (word_congr_support f i r start _ _ hD j).trans (hω j)
    have hW : temporalTrace f i r start (baseOn C c) (W c) = target :=
      chosen_word_spec f hf i r start hr _ _
    have hb : bits = W c :=
      (temporal_trace_bijective (n:=n) f hf i r start (baseOn C c) hr).1
        (ht.trans hW.symm)
    apply Set.mem_iUnion.mpr
    refine ⟨c,?_⟩
    change ∀ z ∈ pivotSet P ∪ C, x z = fill (baseOn C c) P (W c) z
    intro z hz
    rw [← hb]
    exact (hagree z hz).symm
  calc
    _ ≤ μ (⋃ c : ↥C → Bool, A c) := measure_mono hsub
    _ ≤ ∑ c : ↥C → Bool, μ (A c) := measure_iUnion_fintype_le μ A
    _ ≤ ∑ c : ↥C → Bool, ρ ^ n * ∏ z : ↥C, mass z.val (c z) := by
      exact Finset.sum_le_sum fun c _ =>
        filled_cylinder_bound μ X mass ρ hLaw hAtom D P hP c (W c)
    _ = ρ ^ n := by
      rw [← Finset.mul_sum, finite_complement_mass_one C mass hnorm, mul_one]

/-- Actual previously accepted limit layer consumes the derived unconditional
    finite-time word bound; countable site index is the literal integer lattice. -/
theorem cylinder_initial_ae_both {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X : Int → Ω → Bool) (mass : Int → Bool → ℝ≥0∞)
    (ρ : ℝ≥0∞) (hρ : ρ < 1) (hLaw : CylinderLaw μ X mass)
    (hnorm : ∀ z, (∑ b : Bool, mass z b) = 1)
    (hAtom : ∀ z b, mass z b ≤ ρ)
    {w : Nat} (f : LocalRule w) (hf : RightPermutive f) (r : Int) (hr : 0 < r) :
    ∀ᵐ ω ∂μ, ∀ i : Int, ∀ b : Bool, ∀ start : Nat,
      ∃ t : Nat, start ≤ t ∧ run f r t (fun z => X z ω) i = b := by
  apply ae_all_iff.2
  intro i
  apply ae_both_values μ (fun t ω => run f r t (fun z => X z ω) i) ρ hρ
  intro start n b
  exact finite_cylinder_word_bound μ X mass ρ hLaw hnorm hAtom f hf i r
    start hr (fun _ : Fin n => b)

end OPL180Prob
