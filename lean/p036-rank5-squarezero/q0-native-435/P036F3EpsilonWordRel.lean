import P036F3EpsilonJointWords
/- UNCOMPILED generated direct certificate replay. Exact row coefficients are
   consumed from the frozen 72 modular identities, not newly searched.
   Every generated identity is an ordinary Lean linear combination. -/
namespace P036F3Epsilon
open P036F3PointwiseCert RankFiveQ1DoubleWord
variable {W:Type*}[AddCommGroup W][Module F W]
local notation "Ew"=>Module.End F W

structure WordRel (J A:Ew) (v w:W):Prop where
  op0:∀x:W, (J (J (J (x)))) + (-(J (J (J (J (x))))))=0
  op1:∀x:W, (-(J (J (A (x))))) + (J (J (J (x)))) + (-(J (J (J (J (x)))))) + (-(J (J (J (A (x)))))) + (-(J (J (A (J (x)))))) + (-(J (J (A (A (x)))))) + (-(J (A (A (x))))) + (J (A (J (x)))) + (-(J (A (J (J (x)))))) + (-(J (A (J (A (x)))))) + (-(J (A (A (J (x)))))) + (-(J (A (A (A (x)))))) + (-(A (J (A (x))))) + (A (J (J (x)))) + (-(A (J (J (J (x)))))) + (-(A (J (J (A (x)))))) + (-(A (J (A (J (x)))))) + (-(A (J (A (A (x)))))) + (-(A (A (A (x))))) + (A (A (J (x)))) + (-(A (A (J (J (x)))))) + (-(A (A (J (A (x)))))) + (-(A (A (A (J (x)))))) + (-(A (A (A (A (x))))))=0
  op2:∀x:W, (J (J (A (x)))) + (J (J (J (x)))) + (-(J (J (J (J (x)))))) + (J (J (J (A (x))))) + (J (J (A (J (x))))) + (-(J (J (A (A (x)))))) + (-(J (A (A (x))))) + (-(J (A (J (x))))) + (J (A (J (J (x))))) + (-(J (A (J (A (x)))))) + (-(J (A (A (J (x)))))) + (J (A (A (A (x))))) + (-(A (J (A (x))))) + (-(A (J (J (x))))) + (A (J (J (J (x))))) + (-(A (J (J (A (x)))))) + (-(A (J (A (J (x)))))) + (A (J (A (A (x))))) + (A (A (A (x)))) + (A (A (J (x)))) + (-(A (A (J (J (x)))))) + (A (A (J (A (x))))) + (A (A (A (J (x))))) + (-(A (A (A (A (x))))))=0
  source1:(J (J (v))) + (-(J (J (J (v))))) + (-(J (J (A (v))))) + (J (A (v))) + (-(J (A (J (v))))) + (-(J (A (A (v))))) + (A (J (v))) + (-(A (J (J (v))))) + (-(A (J (A (v))))) + (A (A (v))) + (-(A (A (J (v))))) + (-(A (A (A (v))))) + (J (J (w))) + (J (J (J (w)))) + (J (J (A (w)))) + (J (A (w))) + (J (A (J (w)))) + (J (A (A (w)))) + (A (J (w))) + (A (J (J (w)))) + (A (J (A (w)))) + (A (A (w))) + (A (A (J (w)))) + (A (A (A (w))))=0
  source2:(J (J (v))) + (-(J (J (J (v))))) + (J (J (A (v)))) + (-(J (A (v)))) + (J (A (J (v)))) + (-(J (A (A (v))))) + (-(A (J (v)))) + (A (J (J (v)))) + (-(A (J (A (v))))) + (A (A (v))) + (-(A (A (J (v))))) + (A (A (A (v)))) + (-(J (J (w)))) + (-(J (J (J (w))))) + (J (J (A (w)))) + (J (A (w))) + (J (A (J (w)))) + (-(J (A (A (w))))) + (A (J (w))) + (A (J (J (w)))) + (-(A (J (A (w))))) + (-(A (A (w)))) + (-(A (A (J (w))))) + (A (A (A (w))))=0
  A4:∀x:W,A (A (A (A x)))=0
  A3w:A (A (A w))=0

def H (J A:Ew) (t:F):Ew:=J+t • A
-- The two equations below come directly from the literal F1/F2 at
-- repeated epsilon. No formal interpolation over F3 is performed.
theorem build_WordRel (J A:Ew) (v w:W)
    (ho:∀t:F,(H J A t)^2*(t • A+H J A t*(1+(2:F) • H J A t))=0)
    (hs:∀t:F,t≠0→((H J A t)^2) (((1:Ew)+(2:F) • H J A t) v+
      t • ((1:Ew)+H J A t) w)=0)
    (hA4:A^4=0) (hA3:(A^3) w=0):WordRel J A v w:=by
  have h2:(2:F)=-1:=by decide
  have h3 (z:W):z+z+z=0:=by
    calc z+z+z=(3:F) • z:=by rw [show (3:F)=2+1 from by decide,add_smul,two_smul,one_smul]
         _=0:=by rw [show (3:F)=0 from by decide,zero_smul]
  constructor
  · intro x
    have hh:=LinearMap.congr_fun (ho 0) x
    simp [H,pow_succ',Module.End.one_apply,Module.End.mul_apply,LinearMap.add_apply,
      LinearMap.smul_apply,map_add,map_smul,h2] at hh ⊢
    linear_combination (norm:=module) hh <;> decide
  · intro x
    have hh:=LinearMap.congr_fun (ho 1) x
    simp [H,pow_succ',Module.End.one_apply,Module.End.mul_apply,LinearMap.add_apply,
      LinearMap.smul_apply,map_add,map_smul,h2] at hh ⊢
    linear_combination (norm:=module) hh - h3 (J (J (A x))) - h3 (J (A (A x))) - h3 (A (J (A x))) - h3 (A (A (A x)))
  · intro x
    have hh:=LinearMap.congr_fun (ho 2) x
    simp [H,pow_succ',Module.End.one_apply,Module.End.mul_apply,LinearMap.add_apply,
      LinearMap.smul_apply,map_add,map_smul,h2] at hh ⊢
    linear_combination (norm:=module) hh + h3 (J (J (A x))) - h3 (J (A (A x))) - h3 (A (J (A x))) + h3 (A (A (A x)))
  · have hh:=hs 1 one_ne_zero
    simp [H,pow_succ',Module.End.one_apply,Module.End.mul_apply,LinearMap.add_apply,
      LinearMap.smul_apply,map_add,map_smul,h2] at hh ⊢
    linear_combination (norm:=module) hh <;> decide
  · have hh:=hs 2 (by decide)
    simp [H,pow_succ',Module.End.one_apply,Module.End.mul_apply,LinearMap.add_apply,
      LinearMap.smul_apply,map_add,map_smul,h2] at hh ⊢
    linear_combination (norm:=module) hh <;> decide
  · intro x
    simpa [pow_succ',Module.End.mul_apply,Module.End.one_apply] using LinearMap.congr_fun hA4 x
  · simpa [pow_succ',Module.End.mul_apply,Module.End.one_apply] using hA3
end P036F3Epsilon
