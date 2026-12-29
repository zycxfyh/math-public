import RankFiveDimThreeCanonical
import Mathlib.Tactic.NormNum

namespace IndependentDimThreeAudit
open RankFiveNil3 RankFiveRankOneCore RankFiveCubicCoefficient
open scoped Matrix

abbrev Vec := Fin 2 → ℚ
def z : Vec := ![1,0]
def φ : Vec →ₗ[ℚ] ℚ where
  toFun v:=v 1
  map_add' _ _:=rfl
  map_smul' _ _:=rfl
def swap : Module.End ℚ Vec where
  toFun v:=![v 1,v 0]
  map_add' x y:=by funext i; fin_cases i <;> rfl
  map_smul' c x:=by funext i; fin_cases i <;> rfl

theorem z_ne : z≠0 := by
  intro h
  have hh:=congrFun h 0
  norm_num [z] at hh

/-- A real nonzero rank-one pencil satisfies the quartic constraint
when B=0. The positive control is not the all-zero pencil. -/
theorem genuine_rank_one_control :
    rankOne φ z≠0 ∧ ∀t:ℚ,
      F (D (0:Module.End ℚ Vec) φ z t) 0 0 0 z=0 := by
  constructor
  · intro h
    have hh:=congrArg (fun T:Module.End ℚ Vec=>T ![0,1] 0) h
    norm_num [rankOne,φ,z] at hh
  · intro t
    have hz:φ z=0:=rfl
    have h1:D (0:Module.End ℚ Vec) φ z t z=0:=by
      simpa using orbit1 (0:Module.End ℚ Vec) φ z t hz
    rw [F_eval]
    simp [fEval,h1]

/-- B swap gives φ(Bz)=1, so the full universal quartic constraint is
falsified; the annihilated-orbit theorem checks the actual hypothesis. -/
theorem rank_one_bad_orbit_control :
    ¬∀t:ℚ,F (D swap φ z t) 0 0 0 z=0 := by
  intro h
  have hbad:φ (swap z)=0:=(orbit_annihilated swap φ z 0 0 0 (by norm_num) z_ne (by rfl) h).2.1
  norm_num [swap,φ,z] at hbad

theorem regular_matrix_nonzero_control : (J:M3 ℚ)*J≠0 := by
  intro h
  have hh:=congrArg (fun X:M3 ℚ=>X 0 2) h
  simp only [J,Matrix.mul_apply,Fin.sum_univ_succ] at hh
  norm_num at hh

theorem lower_pencil_not_strict_control : ¬StrictUpper (L:M3 ℚ) := by
  intro h
  have hh:=h.2.2.2.1
  norm_num [L] at hh

#check RankFiveDimThreeCanonical.genetic_dim_three_canonical
#check RankFiveDimThreeGenetic.genetic_dim_three_closed
#check RankFiveDimThreeFlag.ambient_W_flag
#check RankFiveFamilyFlag.rank_one_family_flag
#check RankFiveRegular3.regular_eigenline
#check RankFiveRegular3.nontriangular_impossible

#print axioms RankFiveDimThreeCanonical.genetic_dim_three_canonical
#print axioms RankFiveDimThreeGenetic.genetic_dim_three_closed
#print axioms RankFiveDimThreeFlag.ambient_W_flag
#print axioms RankFiveFamilyFlag.rank_one_family_flag
#print axioms RankFiveRegular3.regular_eigenline
#print axioms RankFiveRegular3.nontriangular_impossible
#print axioms RankFiveNil3.classification_at_J
#print axioms RankFiveRankOneStable.common_eigenline
#print axioms genuine_rank_one_control
#print axioms rank_one_bad_orbit_control
#print axioms regular_matrix_nonzero_control
#print axioms lower_pencil_not_strict_control
end IndependentDimThreeAudit
