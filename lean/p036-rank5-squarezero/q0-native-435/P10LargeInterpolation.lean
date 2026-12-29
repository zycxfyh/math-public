import Q0NativeUpper

/-! Arbitrary-point interpolation in a vector space. No division by 3,
no assumption about characteristic, and no field extension. -/
noncomputable section
namespace P10LargeField
variable {K : Type*}[Field K]

/-- At least five distinct field elements. -/
def FivePoints(K:Type*) : Prop:=∃f:Fin 5→K,Function.Injective f

theorem four_nonzero (h:FivePoints K):
    ∃a b c d:K,a≠0 ∧ b≠0 ∧ c≠0 ∧ d≠0 ∧
      a≠b ∧ a≠c ∧ a≠d ∧ b≠c ∧ b≠d ∧ c≠d:=by
  obtain ⟨f,hf⟩:=h
  have hn(i:Fin 5)(hi:i≠0):f i-f 0≠0:=sub_ne_zero.mpr (hf.ne hi)
  have hp(i j:Fin 5)(hij:i≠j):f i-f 0≠f j-f 0:=by
    intro he
    have heq:f i=f j:=by linear_combination he
    exact hij (hf heq)
  exact ⟨f 1-f 0,f 2-f 0,f 3-f 0,f 4-f 0,
    hn 1 (by decide),hn 2 (by decide),hn 3 (by decide),hn 4 (by decide),
    hp 1 2 (by decide),hp 1 3 (by decide),hp 1 4 (by decide),
    hp 2 3 (by decide),hp 2 4 (by decide),hp 3 4 (by decide)⟩

variable {X:Type*}[AddCommGroup X][Module K X]

theorem linear_two(a b:X)(x y:K)(hxy:x≠y)
    (hx:a+x • b=0)(hy:a+y • b=0):a=0∧b=0:=by
  have hz:(y-x) • b=0:=by linear_combination (norm:=module) hy-hx
  have hb:b=0:=(smul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hxy.symm)
  rw [hb,smul_zero,add_zero] at hx
  exact ⟨hx,hb⟩

theorem quadratic_three(a b c:X)(x y z:K)(hxy:x≠y)(hxz:x≠z)(hyz:y≠z)
    (hx:a+x • b+x^2 • c=0)(hy:a+y • b+y^2 • c=0)
    (hz:a+z • b+z^2 • c=0):a=0∧b=0∧c=0:=by
  have hd(t:K)(ht:t≠x)(hh:a+t • b+t^2 • c=0):
      (b+x • c)+t • c=0:=by
    have he:(t-x) • ((b+x • c)+t • c)=0:=by
      linear_combination (norm:=module) hh-hx
    exact (smul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr ht)
  obtain ⟨hb,hc⟩:=linear_two (b+x • c) c y z hyz
    (hd y hxy.symm hy) (hd z hxz.symm hz)
  rw [hc,smul_zero,add_zero] at hb
  rw [hb,hc,smul_zero,smul_zero,add_zero,add_zero] at hx
  exact ⟨hx,hb,hc⟩

theorem cubic_four(a b c d:X)(x y z w:K)
    (hxy:x≠y)(hxz:x≠z)(hxw:x≠w)(hyz:y≠z)(hyw:y≠w)(hzw:z≠w)
    (hx:a+x • b+x^2 • c+x^3 • d=0)
    (hy:a+y • b+y^2 • c+y^3 • d=0)
    (hz:a+z • b+z^2 • c+z^3 • d=0)
    (hw:a+w • b+w^2 • c+w^3 • d=0):a=0∧b=0∧c=0∧d=0:=by
  have hd(t:K)(ht:t≠x)(hh:a+t • b+t^2 • c+t^3 • d=0):
      (b+x • c+x^2 • d)+t • (c+x • d)+t^2 • d=0:=by
    have he:(t-x) • ((b+x • c+x^2 • d)+t • (c+x • d)+t^2 • d)=0:=by
      linear_combination (norm:=module) hh-hx
    exact (smul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr ht)
  obtain ⟨hb,hc,hd'⟩:=quadratic_three (b+x • c+x^2 • d) (c+x • d) d y z w
    hyz hyw hzw (hd y hxy.symm hy) (hd z hxz.symm hz) (hd w hxw.symm hw)
  rw [hd',smul_zero,add_zero] at hc
  rw [hd',hc,smul_zero,smul_zero,add_zero,add_zero] at hb
  rw [hb,hc,hd',smul_zero,smul_zero,smul_zero,add_zero,add_zero,add_zero] at hx
  exact ⟨hx,hb,hc,hd'⟩

end P10LargeField
namespace P10NativeGuardCoefficients
open P10LargeField
variable {K X:Type*}[Field K][AddCommGroup X][Module K X]
theorem cubic_coeffs_five(a b c d:X)(_hTwo:(2:K)≠0)(hFive:FivePoints K)
    (h:∀u:K,u≠0→a+u • b+u^2 • c+u^3 • d=0):
    a=0∧b=0∧c=0∧d=0:=by
  obtain ⟨x,y,z,w,hx,hy,hz,hw,hxy,hxz,hxw,hyz,hyw,hzw⟩:=four_nonzero hFive
  exact cubic_four a b c d x y z w hxy hxz hxw hyz hyw hzw
    (h x hx) (h y hy) (h z hz) (h w hw)

theorem quartic_coeffs_five(a b c d e:X)(hTwo:(2:K)≠0)(hFive:FivePoints K)
    (h:∀u:K,a+u • b+u^2 • c+u^3 • d+u^4 • e=0):
    a=0∧b=0∧c=0∧d=0∧e=0:=by
  have ha:a=0:=by simpa using h 0
  have hx(u:K)(hu:u≠0):b+u • c+u^2 • d+u^3 • e=0:=by
    have hh:u • (b+u • c+u^2 • d+u^3 • e)=0:=by
      have hh:=h u
      rw [ha,zero_add] at hh
      linear_combination (norm:=module) hh
    exact (smul_eq_zero.mp hh).resolve_left hu
  exact ⟨ha,cubic_coeffs_five b c d e hTwo hFive hx⟩

#print axioms P10LargeField.four_nonzero
#print axioms cubic_coeffs_five
#print axioms quartic_coeffs_five
end P10NativeGuardCoefficients
