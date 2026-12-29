import P10SharpFieldTable

noncomputable section
namespace P10SharpField
open Q0Native
open scoped BigOperators
variable {K:Type*}[Field K]
local notation "W"=>WSpace K
local notation "V"=>VSpace K

def g(c:K):V:=(0,2*c,(2:K) • v+w)
def wprime:W:=w+(2:K) • A v+A w
def vprime2:W:=(2:K) • v+(2:K) • J v-(2:K) • A v+J w-A w
theorem gen_defect(c:K)(hTwo:(2:K)≠0):m c E E-E=g c:=by
  apply Prod.ext
  · norm_num [m,product,E,p,n0,g]
  · apply Prod.ext
    · simp [m,product,E,p,n0,g,eps] <;> field_simp [hTwo] <;> ring
    · funext i;fin_cases i <;> norm_num [m,product,E,p,n0,g,T,J,A,v,w,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] <;> ring
theorem gen_w(c:K):m c (g c) (g c)=(4*c^2) • liftW wprime:=by
  apply Prod.ext
  · norm_num [m,product,g,liftW]
  · apply Prod.ext
    · norm_num [m,product,g,liftW]
    · funext i;fin_cases i <;> simp [m,product,g,wprime,liftW,T,J,A,v,w,Pi.add_apply,Pi.smul_apply,smul_eq_mul] <;> ring
theorem gen_v(c:K)(hTwo:(2:K)≠0):
    m c E (g c)-eps c • g c-(2*c) • liftW wprime=c • liftW vprime2:=by
  apply Prod.ext
  · norm_num [m,product,E,p,n0,g,liftW]
  · apply Prod.ext
    · simp [m,product,E,p,n0,g,liftW] <;> ring
    · funext i;fin_cases i <;> simp [m,product,E,p,n0,g,wprime,vprime2,liftW,T,J,A,v,w,eps,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] <;> field_simp [hTwo] <;> ring
theorem g_action(c:K)(z:W):m c (g c) (liftW z)=(2*c^2) • liftW (A z):=by
  apply Prod.ext
  · norm_num [m,product,g,liftW]
  · apply Prod.ext
    · norm_num [m,product,g,liftW]
    · funext i;fin_cases i <;> simp [m,product,g,liftW,T,J,A,v,w,Pi.add_apply,Pi.smul_apply,smul_eq_mul] <;> ring <;> simp
theorem E_action(c:K)(z:W):m c E (liftW z)-eps c • liftW z-c • liftW (A z)=c • liftW (J z):=by
  apply Prod.ext
  · norm_num [m,product,E,p,n0,liftW]
  · apply Prod.ext
    · norm_num [m,product,E,p,n0,liftW]
    · funext i;fin_cases i <;> simp [m,product,E,p,n0,liftW,T,J,A,v,w,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] <;> ring
def seed(i:Fin 12):W:=![vprime2,wprime,J (vprime2),J (wprime),A (vprime2),A (wprime),J (J (vprime2)),J (J (wprime)),J (A (vprime2)),J (A (wprime)),A (J (wprime)),J (A (J (wprime)))] i

#print axioms gen_defect
#print axioms gen_w
#print axioms gen_v
#print axioms g_action
#print axioms E_action
end P10SharpField
