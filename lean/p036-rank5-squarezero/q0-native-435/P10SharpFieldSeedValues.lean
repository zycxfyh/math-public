import P10SharpFieldGenCore

noncomputable section
namespace P10SharpField
variable {K:Type*}[Field K]
local notation "W"=>WSpace K
def seedValue(i:Fin 12):W:=![
  ![0,0,0,0,0,0,-2,-1,2,1,2,0],
  ![0,0,0,0,0,0,2,1,0,0,0,1],
  ![0,0,0,-2,-1,1,0,0,2,0,0,0],
  ![0,0,0,2,1,0,0,0,0,1,0,0],
  ![0,-2,1,-2,0,-2,2,0,0,0,0,0],
  ![0,2,0,0,0,0,0,1,0,0,0,0],
  ![0,2,2,0,2,0,0,0,0,0,0,0],
  ![0,-2,-2,0,-2,1,0,0,0,0,0,0],
  ![3,-4,-4,2,-4,0,0,0,0,0,0,0],
  ![-2,4,4,0,5,0,0,0,0,0,0,0],
  ![2,0,1,0,0,0,0,0,0,0,0,0],
  ![1,0,0,0,0,0,0,0,0,0,0,0]] i
theorem seed_value_0:seed (K:=K) 0=seedValue 0:=by
  funext j;fin_cases j <;> norm_num [seed,seedValue,vprime2,wprime,J,A,v,w,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] <;> ring
theorem seed_value_1:seed (K:=K) 1=seedValue 1:=by
  funext j;fin_cases j <;> norm_num [seed,seedValue,vprime2,wprime,J,A,v,w,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] <;> ring
theorem seed_value_2:seed (K:=K) 2=seedValue 2:=by
  funext j;fin_cases j <;> norm_num [seed,seedValue,vprime2,wprime,J,A,v,w,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] <;> ring
theorem seed_value_3:seed (K:=K) 3=seedValue 3:=by
  funext j;fin_cases j <;> norm_num [seed,seedValue,vprime2,wprime,J,A,v,w,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] <;> ring
theorem seed_value_4:seed (K:=K) 4=seedValue 4:=by
  funext j;fin_cases j <;> norm_num [seed,seedValue,vprime2,wprime,J,A,v,w,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] <;> ring
theorem seed_value_5:seed (K:=K) 5=seedValue 5:=by
  funext j;fin_cases j <;> norm_num [seed,seedValue,vprime2,wprime,J,A,v,w,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] <;> ring
theorem seed_value_6:seed (K:=K) 6=seedValue 6:=by
  funext j;fin_cases j <;> norm_num [seed,seedValue,vprime2,wprime,J,A,v,w,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] <;> ring
theorem seed_value_7:seed (K:=K) 7=seedValue 7:=by
  funext j;fin_cases j <;> norm_num [seed,seedValue,vprime2,wprime,J,A,v,w,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] <;> ring
theorem seed_value_8:seed (K:=K) 8=seedValue 8:=by
  funext j;fin_cases j <;> norm_num [seed,seedValue,vprime2,wprime,J,A,v,w,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] <;> ring
theorem seed_value_9:seed (K:=K) 9=seedValue 9:=by
  funext j;fin_cases j <;> norm_num [seed,seedValue,vprime2,wprime,J,A,v,w,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] <;> ring
theorem seed_value_10:seed (K:=K) 10=seedValue 10:=by
  funext j;fin_cases j <;> norm_num [seed,seedValue,vprime2,wprime,J,A,v,w,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] <;> ring
theorem seed_value_11:seed (K:=K) 11=seedValue 11:=by
  funext j;fin_cases j <;> norm_num [seed,seedValue,vprime2,wprime,J,A,v,w,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] <;> ring
#print axioms seed_value_0
#print axioms seed_value_10
#print axioms seed_value_11
end P10SharpField
