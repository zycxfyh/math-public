import P10SharpFieldSeedValues

noncomputable section
namespace P10SharpField
open Q0Native
open scoped BigOperators
variable {K:Type*}[Field K]
local notation "W"=>WSpace K
local notation "V"=>VSpace K

/-! Each original rational inverse relation is doubled, so these
basis identities use only integer arithmetic and hold in every field. -/
theorem basis_eq_0:(2:K) • eu (K:=K) 0=(2:K) • seed 11:=by
  simp only [seed_value_0, seed_value_1, seed_value_2, seed_value_3, seed_value_4, seed_value_5, seed_value_6, seed_value_7, seed_value_8, seed_value_9, seed_value_10, seed_value_11]
  funext j;fin_cases j <;> norm_num [eu,seedValue,Pi.add_apply,Pi.smul_apply,smul_eq_mul] <;> ring

theorem basis_eq_1:(2:K) • eu (K:=K) 1=(5:K) • seed 6 + (-2:K) • seed 9 + (-2:K) • seed 10:=by
  simp only [seed_value_0, seed_value_1, seed_value_2, seed_value_3, seed_value_4, seed_value_5, seed_value_6, seed_value_7, seed_value_8, seed_value_9, seed_value_10, seed_value_11]
  funext j;fin_cases j <;> norm_num [eu,seedValue,Pi.add_apply,Pi.smul_apply,smul_eq_mul] <;> ring

theorem basis_eq_2:(2:K) • eu (K:=K) 2=(2:K) • seed 10 + (-4:K) • seed 11:=by
  simp only [seed_value_0, seed_value_1, seed_value_2, seed_value_3, seed_value_4, seed_value_5, seed_value_6, seed_value_7, seed_value_8, seed_value_9, seed_value_10, seed_value_11]
  funext j;fin_cases j <;> norm_num [eu,seedValue,Pi.add_apply,Pi.smul_apply,smul_eq_mul] <;> ring

theorem basis_eq_3:(2:K) • eu (K:=K) 3=(2:K) • seed 6 + (1:K) • seed 8 + (-3:K) • seed 11:=by
  simp only [seed_value_0, seed_value_1, seed_value_2, seed_value_3, seed_value_4, seed_value_5, seed_value_6, seed_value_7, seed_value_8, seed_value_9, seed_value_10, seed_value_11]
  funext j;fin_cases j <;> norm_num [eu,seedValue,Pi.add_apply,Pi.smul_apply,smul_eq_mul] <;> ring

theorem basis_eq_4:(2:K) • eu (K:=K) 4=(-4:K) • seed 6 + (2:K) • seed 9 + (4:K) • seed 11:=by
  simp only [seed_value_0, seed_value_1, seed_value_2, seed_value_3, seed_value_4, seed_value_5, seed_value_6, seed_value_7, seed_value_8, seed_value_9, seed_value_10, seed_value_11]
  funext j;fin_cases j <;> norm_num [eu,seedValue,Pi.add_apply,Pi.smul_apply,smul_eq_mul] <;> ring

theorem basis_eq_5:(2:K) • eu (K:=K) 5=(2:K) • seed 6 + (2:K) • seed 7:=by
  simp only [seed_value_0, seed_value_1, seed_value_2, seed_value_3, seed_value_4, seed_value_5, seed_value_6, seed_value_7, seed_value_8, seed_value_9, seed_value_10, seed_value_11]
  funext j;fin_cases j <;> norm_num [eu,seedValue,Pi.add_apply,Pi.smul_apply,smul_eq_mul] <;> ring

theorem basis_eq_6:(2:K) • eu (K:=K) 6=(1:K) • seed 4 + (9:K) • seed 6 + (2:K) • seed 7 + (1:K) • seed 8 + (-2:K) • seed 9 + (-3:K) • seed 10 + (-1:K) • seed 11:=by
  simp only [seed_value_0, seed_value_1, seed_value_2, seed_value_3, seed_value_4, seed_value_5, seed_value_6, seed_value_7, seed_value_8, seed_value_9, seed_value_10, seed_value_11]
  funext j;fin_cases j <;> norm_num [eu,seedValue,Pi.add_apply,Pi.smul_apply,smul_eq_mul] <;> ring

theorem basis_eq_7:(2:K) • eu (K:=K) 7=(2:K) • seed 5 + (-10:K) • seed 6 + (4:K) • seed 9 + (4:K) • seed 10:=by
  simp only [seed_value_0, seed_value_1, seed_value_2, seed_value_3, seed_value_4, seed_value_5, seed_value_6, seed_value_7, seed_value_8, seed_value_9, seed_value_10, seed_value_11]
  funext j;fin_cases j <;> norm_num [eu,seedValue,Pi.add_apply,Pi.smul_apply,smul_eq_mul] <;> ring

theorem basis_eq_8:(2:K) • eu (K:=K) 8=(1:K) • seed 2 + (-1:K) • seed 6 + (-1:K) • seed 7 + (1:K) • seed 8 + (1:K) • seed 9 + (-1:K) • seed 11:=by
  simp only [seed_value_0, seed_value_1, seed_value_2, seed_value_3, seed_value_4, seed_value_5, seed_value_6, seed_value_7, seed_value_8, seed_value_9, seed_value_10, seed_value_11]
  funext j;fin_cases j <;> norm_num [eu,seedValue,Pi.add_apply,Pi.smul_apply,smul_eq_mul] <;> ring

theorem basis_eq_9:(2:K) • eu (K:=K) 9=(2:K) • seed 3 + (-2:K) • seed 8 + (-2:K) • seed 9 + (2:K) • seed 11:=by
  simp only [seed_value_0, seed_value_1, seed_value_2, seed_value_3, seed_value_4, seed_value_5, seed_value_6, seed_value_7, seed_value_8, seed_value_9, seed_value_10, seed_value_11]
  funext j;fin_cases j <;> norm_num [eu,seedValue,Pi.add_apply,Pi.smul_apply,smul_eq_mul] <;> ring

theorem basis_eq_10:(2:K) • eu (K:=K) 10=(1:K) • seed 0 + (-1:K) • seed 2 + (-1:K) • seed 3 + (1:K) • seed 4 + (1:K) • seed 5 + (5:K) • seed 6 + (3:K) • seed 7 + (1:K) • seed 8 + (-1:K) • seed 10 + (-1:K) • seed 11:=by
  simp only [seed_value_0, seed_value_1, seed_value_2, seed_value_3, seed_value_4, seed_value_5, seed_value_6, seed_value_7, seed_value_8, seed_value_9, seed_value_10, seed_value_11]
  funext j;fin_cases j <;> norm_num [eu,seedValue,Pi.add_apply,Pi.smul_apply,smul_eq_mul] <;> ring

theorem basis_eq_11:(2:K) • eu (K:=K) 11=(2:K) • seed 1 + (-2:K) • seed 4 + (-2:K) • seed 5 + (-8:K) • seed 6 + (-4:K) • seed 7 + (-2:K) • seed 8 + (2:K) • seed 10 + (2:K) • seed 11:=by
  simp only [seed_value_0, seed_value_1, seed_value_2, seed_value_3, seed_value_4, seed_value_5, seed_value_6, seed_value_7, seed_value_8, seed_value_9, seed_value_10, seed_value_11]
  funext j;fin_cases j <;> norm_num [eu,seedValue,Pi.add_apply,Pi.smul_apply,smul_eq_mul] <;> ring

#print axioms basis_eq_0
#print axioms basis_eq_1
#print axioms basis_eq_2
#print axioms basis_eq_3
#print axioms basis_eq_4
#print axioms basis_eq_5
#print axioms basis_eq_6
#print axioms basis_eq_7
#print axioms basis_eq_8
#print axioms basis_eq_9
#print axioms basis_eq_10
#print axioms basis_eq_11
#print axioms gen_v
#print axioms gen_w
end P10SharpField
