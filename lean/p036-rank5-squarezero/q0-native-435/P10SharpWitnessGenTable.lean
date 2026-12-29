import P10SharpWitnessTable

/-! UNCOMPILED actual generator proof using explicit seed words and
rational linear identities from the fixed table. No RREF oracle. -/
noncomputable section
namespace P10SharpWitness
open Q0Native
open scoped BigOperators

def g:V:=(0,2,(2:ℚ) • v+w)
def wprime:W:=w+(2:ℚ) • A v+A w
def vprime2:W:=(2:ℚ) • v+(2:ℚ) • J v-(2:ℚ) • A v+J w-A w
theorem gen_defect:m E E-E=g:=by
  apply Prod.ext
  · norm_num [m,product,E,p,n0,g]
  · apply Prod.ext
    · norm_num [m,product,E,p,n0,g]
    · funext i;fin_cases i <;> norm_num [m,product,E,p,n0,g,T,J,A,v,w,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
theorem gen_w:m g g=(4:ℚ) • liftW wprime:=by
  apply Prod.ext
  · norm_num [m,product,g,liftW]
  · apply Prod.ext
    · norm_num [m,product,g,liftW]
    · funext i;fin_cases i <;> norm_num [m,product,g,wprime,liftW,T,J,A,v,w,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
theorem gen_v:m E g-(3/2:ℚ) • g-(2:ℚ) • liftW wprime=liftW vprime2:=by
  apply Prod.ext
  · norm_num [m,product,E,p,n0,g,liftW]
  · apply Prod.ext
    · norm_num [m,product,E,p,n0,g,liftW]
    · funext i;fin_cases i <;> norm_num [m,product,E,p,n0,g,wprime,vprime2,liftW,T,J,A,v,w,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
theorem g_action(z:W):m g (liftW z)=(2:ℚ) • liftW (A z):=by
  apply Prod.ext
  · norm_num [m,product,g,liftW]
  · apply Prod.ext
    · norm_num [m,product,g,liftW]
    · funext i;fin_cases i <;> simp [m,product,g,liftW,T,J,A,v,w,Pi.add_apply,Pi.smul_apply,smul_eq_mul] <;> ring
theorem E_action(z:W):m E (liftW z)-(3/2:ℚ) • liftW z-liftW (A z)=liftW (J z):=by
  apply Prod.ext
  · norm_num [m,product,E,p,n0,liftW]
  · apply Prod.ext
    · norm_num [m,product,E,p,n0,liftW]
    · funext i;fin_cases i <;> simp [m,product,E,p,n0,liftW,T,J,A,v,w,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] <;> ring
def seed(i:Fin 12):W:=![vprime2,wprime,J (vprime2),J (wprime),A (vprime2),A (wprime),J (J (vprime2)),J (J (wprime)),J (A (vprime2)),J (A (wprime)),A (J (wprime)),J (A (J (wprime)))] i

theorem basis_eq_0:eu 0=((1:ℚ)/1) • seed 11:=by
  funext j;fin_cases j <;> norm_num [eu,seed,vprime2,wprime,J,A,v,w,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]

theorem basis_eq_1:eu 1=((5:ℚ)/2) • seed 6 + ((-1:ℚ)/1) • seed 9 + ((-1:ℚ)/1) • seed 10:=by
  funext j;fin_cases j <;> norm_num [eu,seed,vprime2,wprime,J,A,v,w,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]

theorem basis_eq_2:eu 2=((1:ℚ)/1) • seed 10 + ((-2:ℚ)/1) • seed 11:=by
  funext j;fin_cases j <;> norm_num [eu,seed,vprime2,wprime,J,A,v,w,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]

theorem basis_eq_3:eu 3=((1:ℚ)/1) • seed 6 + ((1:ℚ)/2) • seed 8 + ((-3:ℚ)/2) • seed 11:=by
  funext j;fin_cases j <;> norm_num [eu,seed,vprime2,wprime,J,A,v,w,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]

theorem basis_eq_4:eu 4=((-2:ℚ)/1) • seed 6 + ((1:ℚ)/1) • seed 9 + ((2:ℚ)/1) • seed 11:=by
  funext j;fin_cases j <;> norm_num [eu,seed,vprime2,wprime,J,A,v,w,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]

theorem basis_eq_5:eu 5=((1:ℚ)/1) • seed 6 + ((1:ℚ)/1) • seed 7:=by
  funext j;fin_cases j <;> norm_num [eu,seed,vprime2,wprime,J,A,v,w,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]

theorem basis_eq_6:eu 6=((1:ℚ)/2) • seed 4 + ((9:ℚ)/2) • seed 6 + ((1:ℚ)/1) • seed 7 + ((1:ℚ)/2) • seed 8 + ((-1:ℚ)/1) • seed 9 + ((-3:ℚ)/2) • seed 10 + ((-1:ℚ)/2) • seed 11:=by
  funext j;fin_cases j <;> norm_num [eu,seed,vprime2,wprime,J,A,v,w,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]

theorem basis_eq_7:eu 7=((1:ℚ)/1) • seed 5 + ((-5:ℚ)/1) • seed 6 + ((2:ℚ)/1) • seed 9 + ((2:ℚ)/1) • seed 10:=by
  funext j;fin_cases j <;> norm_num [eu,seed,vprime2,wprime,J,A,v,w,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]

theorem basis_eq_8:eu 8=((1:ℚ)/2) • seed 2 + ((-1:ℚ)/2) • seed 6 + ((-1:ℚ)/2) • seed 7 + ((1:ℚ)/2) • seed 8 + ((1:ℚ)/2) • seed 9 + ((-1:ℚ)/2) • seed 11:=by
  funext j;fin_cases j <;> norm_num [eu,seed,vprime2,wprime,J,A,v,w,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]

theorem basis_eq_9:eu 9=((1:ℚ)/1) • seed 3 + ((-1:ℚ)/1) • seed 8 + ((-1:ℚ)/1) • seed 9 + ((1:ℚ)/1) • seed 11:=by
  funext j;fin_cases j <;> norm_num [eu,seed,vprime2,wprime,J,A,v,w,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]

theorem basis_eq_10:eu 10=((1:ℚ)/2) • seed 0 + ((-1:ℚ)/2) • seed 2 + ((-1:ℚ)/2) • seed 3 + ((1:ℚ)/2) • seed 4 + ((1:ℚ)/2) • seed 5 + ((5:ℚ)/2) • seed 6 + ((3:ℚ)/2) • seed 7 + ((1:ℚ)/2) • seed 8 + ((-1:ℚ)/2) • seed 10 + ((-1:ℚ)/2) • seed 11:=by
  funext j;fin_cases j <;> norm_num [eu,seed,vprime2,wprime,J,A,v,w,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]

theorem basis_eq_11:eu 11=((1:ℚ)/1) • seed 1 + ((-1:ℚ)/1) • seed 4 + ((-1:ℚ)/1) • seed 5 + ((-4:ℚ)/1) • seed 6 + ((-2:ℚ)/1) • seed 7 + ((-1:ℚ)/1) • seed 8 + ((1:ℚ)/1) • seed 10 + ((1:ℚ)/1) • seed 11:=by
  funext j;fin_cases j <;> norm_num [eu,seed,vprime2,wprime,J,A,v,w,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]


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
#print axioms gen_defect
#print axioms gen_w
#print axioms gen_v
#print axioms g_action
#print axioms E_action
end P10SharpWitness
