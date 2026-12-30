/- P045 sharpness of the best abstract conditional finite factor.
   UNCOMPILED; profiles are scalar input witnesses, not tiling realizations. -/
import P045ExactFactors
import IndependentP045Fresh
namespace P045
open Finset
open scoped BigOperators

/-- The exact worst permitted profile without the packing-area cap. -/
noncomputable def extremalA (k : ℕ) : ℝ :=
  if k=3 then 7/4 else if k=4 then 4/3 else if k=5 then 5/4
  else if k=6 then 7/6 else if k=7 then 13/12 else 1

theorem extremalA_valid : Areas 1 extremalA := by
  constructor
  · norm_num
  · intro k hk
    by_cases h:k<8
    · interval_cases k <;> norm_num [extremalA]
    · simp [extremalA,show k≠3 by omega,show k≠4 by omega,
        show k≠5 by omega,show k≠6 by omega,show k≠7 by omega]
  · intro k hk h6
    interval_cases k <;> norm_num [extremalA]
  · intro k hk
    by_cases h:k<8
    · interval_cases k <;> norm_num [extremalA]
    · simp [extremalA,show k≠3 by omega,show k≠4 by omega,
        show k≠5 by omega,show k≠6 by omega,show k≠7 by omega] <;> norm_num
  · intro k hk
    by_cases h:k<8
    · interval_cases k <;> norm_num [extremalA]
    · simp [extremalA,show k≠3 by omega,show k≠4 by omega,
        show k≠5 by omega,show k≠6 by omega,show k≠7 by omega] <;> norm_num
  · norm_num [extremalA]
  · norm_num [extremalA]
  · intro k hk
    by_cases h:k<8
    · interval_cases k <;> norm_num [extremalA]
    · have hh : (8:ℝ)≤k := by exact_mod_cast (show 8≤k by omega)
      simp [extremalA,show k≠3 by omega,show k≠4 by omega,
        show k≠5 by omega,show k≠6 by omega,show k≠7 by omega]
      linarith

def extremalSides (i : Fin 2) : ℕ := if i=0 then 4 else 8
noncomputable def extremalPer (i : Fin 2) : ℝ :=
  2*Real.sqrt (extremalA (extremalSides i))
theorem extremal_side_min (i : Fin 2) : 3≤extremalSides i := by
  unfold extremalSides
  split <;> omega
theorem extremal_side_count :
    (∑ i : Fin 2,(extremalSides i:ℝ))≤6*(Fintype.card (Fin 2):ℝ)+0 := by
  norm_num [Fin.sum_univ_succ,extremalSides]

theorem extremalA_sum :
    (∑ i : Fin 2,extremalPer i)=2*(exactRoot+1) := by
  norm_num [Fin.sum_univ_succ,extremalPer,extremalSides,extremalA,exactRoot] <;> ring

theorem extremalB_sum :
    (∑ i : Fin 3,P045Fresh.per i)=2*(exactRoot+2) := by
  norm_num [Fin.sum_univ_succ,P045Fresh.per,P045Fresh.sides,sampleA,exactRoot] <;> ring

/-- Exact scalar witness, without additional cap. -/
theorem extremalA_factor_iff (q : ℝ) :
    (2*q*Real.sqrt (extremalA 6)*(Fintype.card (Fin 2):ℝ)
      ≤ ∑ i : Fin 2,extremalPer i) ↔ q≤exactA := by
  have h6 : extremalA 6=7/6 := by norm_num [extremalA]
  have hc : (Fintype.card (Fin 2):ℝ)=2 := by norm_num
  rw [extremalA_sum,h6,hc]
  unfold exactA
  rw [le_div_iff₀ (show 0<2*Real.sqrt (7/6) by positivity)]
  constructor <;> intro h <;> nlinarith only [h]

/-- Uses previously accepted sample profile and side-count data with the cap. -/
theorem extremalB_factor_iff (q : ℝ) :
    (2*q*Real.sqrt (sampleA 6)*(Fintype.card (Fin 3):ℝ)
      ≤ ∑ i : Fin 3,P045Fresh.per i) ↔ q≤exactB := by
  have h6 : sampleA 6=10/9 := by norm_num [sampleA]
  have hc : (Fintype.card (Fin 3):ℝ)=3 := by norm_num
  rw [extremalB_sum,h6,hc]
  unfold exactB
  rw [le_div_iff₀ (show 0<3*Real.sqrt (10/9) by positivity)]
  constructor <;> intro h <;> nlinarith only [h]

theorem extremalA_equality :
    2*exactA*Real.sqrt (extremalA 6)*(Fintype.card (Fin 2):ℝ)
      = ∑ i : Fin 2,extremalPer i := by
  rw [extremalA_sum,show extremalA 6=7/6 by norm_num [extremalA],
    show (Fintype.card (Fin 2):ℝ)=2 by norm_num]
  calc
    2*exactA*Real.sqrt (7/6)*2=2*(exactA*(2*Real.sqrt (7/6))) := by ring
    _ = 2*(exactRoot+1) := by
      unfold exactA
      rw [div_mul_cancel₀ _ (show 2*Real.sqrt (7/6)≠0 by positivity)]

theorem extremalB_equality :
    2*exactB*Real.sqrt (sampleA 6)*(Fintype.card (Fin 3):ℝ)
      = ∑ i : Fin 3,P045Fresh.per i := by
  rw [extremalB_sum,show sampleA 6=10/9 by norm_num [sampleA],
    show (Fintype.card (Fin 3):ℝ)=3 by norm_num]
  calc
    2*exactB*Real.sqrt (10/9)*3=2*(exactB*(3*Real.sqrt (10/9))) := by ring
    _ = 2*(exactRoot+2) := by
      unfold exactB
      rw [div_mul_cancel₀ _ (show 3*Real.sqrt (10/9)≠0 by positivity)]

/-- Identical finite input proposition, restricted to small types solely to
    allow one universal scalar admissibility predicate. The lower bound
    itself remains universe-polymorphic in finite_exactA/finite_exactB.
    The augmented input adds the *explicit* area cap, not a geometric axiom. -/
def AdmissibleFiniteFactor (augmented : Bool) (q : ℝ) : Prop :=
  ∀ (I : Type) [Fintype I] (w : ℝ) (A : ℕ→ℝ), Areas w A →
    (augmented=true → A 6≤9/8*w) →
    ∀ (k : I→ℕ), (∀ i,3≤k i) → ∀ (P : I→ℝ),
      (∀ i,2*Real.sqrt (A (k i))≤P i) → ∀ E : ℝ, 0≤E →
      (∑ i : I,(k i:ℝ))≤6*(Fintype.card I:ℝ)+E →
      2*q*Real.sqrt (A 6)*(Fintype.card I:ℝ)-2*q*Real.sqrt (A 6)*E
        ≤ ∑ i : I,P i

/-- The largest coefficient allowed by precisely the unaugmented abstract
    finite hypotheses. This is not a geometric sharpness statement. -/
theorem exactA_greatest :
    IsGreatest {q : ℝ | AdmissibleFiniteFactor false q} exactA := by
  constructor
  · intro I _ w A h _ k hk P hP E hE hs
    exact finite_exactA w A h k hk P hP E hE hs
  · intro q hq
    have hq' : AdmissibleFiniteFactor false q := hq
    have hw := hq' (Fin 2) 1 extremalA extremalA_valid
      (by intro hh; cases hh) extremalSides extremal_side_min
      extremalPer (fun _ => le_rfl) 0 (by norm_num) extremal_side_count
    exact (extremalA_factor_iff q).mp (by simpa using hw)

/-- The largest coefficient allowed by precisely the cap-augmented abstract
    finite hypotheses. Existing verified sampleA supplies the extremizer. -/
theorem exactB_greatest :
    IsGreatest {q : ℝ | AdmissibleFiniteFactor true q} exactB := by
  constructor
  · intro I _ w A h hcap k hk P hP E hE hs
    exact finite_exactB w A h (hcap rfl) k hk P hP E hE hs
  · intro q hq
    have hq' : AdmissibleFiniteFactor true q := hq
    have hw := hq' (Fin 3) 1 sampleA sampleAreas
      (by intro _; norm_num [sampleA]) P045Fresh.sides P045Fresh.side_min
      P045Fresh.per (fun _ => le_rfl) 0 (by norm_num) P045Fresh.side_count
    exact (extremalB_factor_iff q).mp (by simpa using hw)

/-- Sharpness has an explicit strict failure control. -/
theorem largerA_rejected {q : ℝ} (hq : exactA<q) :
    ¬AdmissibleFiniteFactor false q := by
  intro h
  exact not_lt_of_ge (exactA_greatest.2 h) hq

theorem largerB_rejected {q : ℝ} (hq : exactB<q) :
    ¬AdmissibleFiniteFactor true q := by
  intro h
  exact not_lt_of_ge (exactB_greatest.2 h) hq

#print axioms extremalA_valid
#print axioms extremalA_equality
#print axioms extremalB_equality
#print axioms extremalA_factor_iff
#print axioms extremalB_factor_iff
#print axioms exactA_greatest
#print axioms exactB_greatest
#print axioms largerA_rejected
#print axioms largerB_rejected
end P045
