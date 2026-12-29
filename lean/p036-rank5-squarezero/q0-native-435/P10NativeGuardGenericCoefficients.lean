import P10NativeGuardCoefficients
/-! General endomorphism version reusing the verified finite interpolation. -/
noncomputable section
namespace P10NativeGuardGenericCoefficients
open P10NativeGuardCoefficients RankFiveQ1IdempotentSourceQuartic RankFiveQ1IdempotentResonance
variable {K W:Type*}[Field K][AddCommGroup W][Module K W]
local notation "E"=>Module.End K W
theorem source_coeffs_generic(T A:E)(ε p1 p0:K)(v w:W)
    (hA3:(A^3) w=0)(hTwo:(2:K)≠0)(hThree:(3:K)≠0)
    (h:∀u:K,u≠0→sourceValue T A ε p1 p0 v w u=0):
    let P0:=quad T p1 p0
    let C1:=T*A+A*T+p1 • A
    let Y0:=(2:K) • T v-v
    let Y1:=(2:K) • A v+T w+(ε-1) • w
    let Y2:=A w
    P0 Y0=0∧P0 Y1+C1 Y0=0∧P0 Y2+C1 Y1+(A^2) Y0=0∧
    C1 Y2+(A^2) Y1=0:=by
  dsimp
  let P0:=quad T p1 p0
  let C1:=T*A+A*T+p1 • A
  let Y0:=(2:K) • T v-v
  let Y1:=(2:K) • A v+T w+(ε-1) • w
  let Y2:=A w
  have he(u:K):sourceValue T A ε p1 p0 v w u=
    P0 Y0+u • (P0 Y1+C1 Y0)+u^2 • (P0 Y2+C1 Y1+(A^2) Y0)+u^3 • (C1 Y2+(A^2) Y1):=by
    have hz:A (A (A w))=0:=by simpa [pow_succ,Module.End.mul_apply] using hA3
    simp [sourceValue,quad,P0,C1,Y0,Y1,Y2,pow_two,pow_succ,
      Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,
      map_add,map_sub,map_smul,smul_add,smul_sub,smul_smul,hz] <;> module
  have hh:=cubic_coeffs (P0 Y0) _ _ _ hTwo hThree (fun u hu=>by rw [←he];exact h u hu)
  simpa [P0,C1,Y0,Y1,Y2] using hh

theorem operator_coeffs_generic(T A:E)(ε p1 p0:K)(hTwo:(2:K)≠0)(hThree:(3:K)≠0)
    (h:∀u:K,opValue T A ε p1 p0 u=0):
    let P0:=quad T p1 p0
    let C1:=T*A+A*T+p1 • A
    let J0:=(T-ε • 1)*((2:K) • T-1)
    let J1:=(2:K) • (T*A+A*T-A)
    let J2:=(2:K) • A^2
    P0*J0=0∧C1*J0+P0*J1=0∧
    A^2*J0+C1*J1+P0*J2=0∧A^2*J1+C1*J2=0∧A^2*J2=0:=by
  dsimp
  let P0:=quad T p1 p0
  let C1:=T*A+A*T+p1 • A
  let J0:=(T-ε • 1)*((2:K) • T-1)
  let J1:=(2:K) • (T*A+A*T-A)
  let J2:=(2:K) • A^2
  have he(u:K):opValue T A ε p1 p0 u=
      P0*J0+u • (C1*J0+P0*J1)+u^2 • (A^2*J0+C1*J1+P0*J2)+
      u^3 • (A^2*J1+C1*J2)+u^4 • (A^2*J2):=by
    apply LinearMap.ext
    intro x
    simp [opValue,quad,P0,C1,J0,J1,J2,pow_two,pow_succ,Module.End.mul_apply,
      Module.End.one_apply,LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,
      map_add,map_sub,map_smul,smul_add,smul_sub,smul_smul] <;> module
  have hh:=quartic_coeffs (P0*J0) _ _ _ _ hTwo hThree (fun u=>by rw [←he];exact h u)
  simpa [P0,C1,J0,J1,J2] using hh

#print axioms source_coeffs_generic
#print axioms operator_coeffs_generic
end P10NativeGuardGenericCoefficients
