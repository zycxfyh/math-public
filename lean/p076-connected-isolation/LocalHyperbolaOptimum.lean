/- P076 local parameter optimum, uncompiled qualification candidate.
Use only verified native cut/connector-capacity theorems. -/
import GeneralVariableIndependentAudit
namespace BlockIsolation.Variable
open Finset SimpleGraph
open scoped BigOperators ENat

def ceilPos (l t:ℕ):ℕ := (l+t-1)/t

theorem ceilPos_le_iff {l t a:ℕ}(ht:0<t):
    ceilPos l t≤a↔l≤t*a:=by
  unfold ceilPos
  rw [Nat.div_le_iff_le_mul_add_pred ht]
  omega

theorem ceilPos_positive {l t:ℕ}(hl:0<l)(ht:0<t):0<ceilPos l t:=by
  by_contra! h
  have hh:=(ceilPos_le_iff ht).mp h
  simp at hh
  omega

def supportFloor (r l:ℕ):ℕ := max 1 (l+1-r)
def fixedSupportFloor (r l T:ℕ):ℕ := max (supportFloor r l) (l+1-T)
def fixedSupport (r l T t:ℕ):ℕ := max (fixedSupportFloor r l T) (ceilPos l t)

/-- For fixed T and t the exact minimum local region total can be
attained with k=r and s=fixedSupport. No independent optimization
on k is needed: transfer k-r to the support group. -/
theorem fixed_support_lower {t s k r l T:ℕ}(ht:0<t)(hs:0<s)(hT:0<T)(hk:r≤k)
    (hb:l≤t*s)(hp:l≤k+s-1)(hc:l≤T-1+s)(hr:0<r):
    r+fixedSupport r l T t≤s+k:=by
  have hceil:ceilPos l t≤s:=(ceilPos_le_iff ht).mpr hb
  unfold fixedSupport fixedSupportFloor supportFloor
  omega

theorem fixed_support_attains {t r l T:ℕ}(ht:0<t)(hT:0<T)(hr:0<r):
    0<fixedSupport r l T t ∧
    l≤t*fixedSupport r l T t ∧
    l≤r+fixedSupport r l T t-1 ∧
    l≤T-1+fixedSupport r l T t:=by
  have hf:1≤fixedSupport r l T t:=by unfold fixedSupport fixedSupportFloor supportFloor;omega
  have hceil:ceilPos l t≤fixedSupport r l T t:=le_max_right _ _
  refine ⟨by omega,(ceilPos_le_iff ht).mp hceil,?_,?_⟩
  · unfold fixedSupport fixedSupportFloor supportFloor; omega
  · unfold fixedSupport fixedSupportFloor supportFloor; omega

/-- The unconstrained two-part sum minimum is the previously verified
balanced-capacity minimum for q=2. -/
noncomputable def twoPartMinimum (l:ℕ):ℕ := connectorMinimum 2 l (by decide)

theorem twoPart_spec(l:ℕ):
    IsLeast {p:ℕ|2≤p∧l≤(p/2)*(p-p/2)} (twoPartMinimum l):=
  connectorMinimum_spec 2 l (by decide)

/-- Product of any two positive parts is at most the balanced product. -/
theorem pair_product_le (x y:ℕ):x*y≤balancedCapacity 2 (x+y):=by
  let a:=(x+y)/2
  have hq:2*a≤x+y:=by
    have h:=Nat.div_mul_le_self (x+y) 2
    rw [Nat.mul_comm] at h
    exact h
  have ha:a≤x+y-a:=by omega
  change x*y≤a*(x+y-a)
  by_cases hxy:x≤y
  · have hx:x≤a:=(Nat.le_div_iff_mul_le (by decide)).mpr (by omega)
    have hh:=BlockIsolation.cross_product_lower a (x+y-a) x hx (hx.trans ha)
    rw [show a+(x+y-a)=x+y by omega,show x+y-x=y by omega] at hh
    exact hh
  · have hy:y≤a:=(Nat.le_div_iff_mul_le (by decide)).mpr (by omega)
    have hh:=BlockIsolation.cross_product_lower a (x+y-a) y hy (hy.trans ha)
    rw [show a+(x+y-a)=x+y by omega,show x+y-y=x by omega,Nat.mul_comm y x] at hh
    exact hh

theorem twoPart_lower {l x y:ℕ}(hx:0<x)(hy:0<y)(h:l≤x*y):
    twoPartMinimum l≤x+y:=
  (twoPart_spec l).2 ⟨by omega,h.trans (pair_product_le x y)⟩

/-- Minimum of x+y with x,y positive, y>=d and xy>=l. The
unconstrained balanced sum is p. If d exceeds its larger half,
the support lower bound is active and y=d is optimal. -/
noncomputable def localPairSum (l d:ℕ):ℕ :=
  let p:=twoPartMinimum l
  if d≤p-p/2 then p else d+ceilPos l d

noncomputable def localPairS (l d:ℕ):ℕ := max d (twoPartMinimum l/2)

noncomputable def localPairC (l d:ℕ):ℕ :=
  let p:=twoPartMinimum l
  if d≤p-p/2 then p-localPairS l d else ceilPos l d

theorem local_pair_minimum {l d:ℕ}(hl:0<l)(hd:0<d):
    let a:=localPairC l d
    let b:=localPairS l d
    0<a∧0<b∧d≤b∧l≤a*b∧a+b=localPairSum l d ∧
    ∀ x y:ℕ,0<x→0<y→d≤y→l≤x*y→localPairSum l d≤x+y:=by
  classical
  let p:=twoPartMinimum l
  let A:=p/2
  let B:=p-p/2
  have hp:2≤p∧l≤A*B:=(twoPart_spec l).1
  have hdiv:2*A+p%2=p:=Nat.div_add_mod p 2
  have hmod:p%2<2:=Nat.mod_lt p (by decide)
  have hA:0<A:=by omega
  have hB:0<B:=by omega
  have hAB:A≤B:=by omega
  have hBA:B≤A+1:=by omega
  by_cases h:d≤B
  · have hS:localPairS l d=max d A:=rfl
    have hC:localPairC l d=p-max d A:=by unfold localPairC;rw [if_pos h,hS]
    have hSum:localPairSum l d=p:=by unfold localPairSum;rw [if_pos h]
    have hmin:A≤max d A:=le_max_right _ _
    have hmax:max d A≤B:=max_le h hAB
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · rw [hC]; omega
    · rw [hS]; omega
    · rw [hS]; exact le_max_left _ _
    · rw [hC,hS]
      have hh:max d A=A∨max d A=B:=by omega
      rcases hh with hh|hh
      · rw [hh,show p-A=B by rfl,Nat.mul_comm]; exact hp.2
      · rw [hh,show p-B=A by omega]; exact hp.2
    · rw [hC,hS,hSum]; omega
    · intro x y hx hy hdy hxy
      rw [hSum]
      exact twoPart_lower hx hy hxy
  · have hlt:B<d:=by omega
    have hS:localPairS l d=d:=by unfold localPairS;exact max_eq_left (by omega)
    have hC:localPairC l d=ceilPos l d:=by unfold localPairC;rw [if_neg h]
    have hSum:localPairSum l d=d+ceilPos l d:=by unfold localPairSum;rw [if_neg h]
    have hceil:ceilPos l d≤d:=(ceilPos_le_iff hd).mpr (hp.2.trans (Nat.mul_le_mul (hAB.trans (by omega)) (by omega)))
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · rw [hC];exact ceilPos_positive hl hd
    · rw [hS];exact hd
    · rw [hS]
    · rw [hC,hS,Nat.mul_comm];exact (ceilPos_le_iff hd).mp le_rfl
    · rw [hC,hS,hSum];omega
    · intro x y hx hy hdy hxy
      rw [hSum]
      by_contra! hn
      have hxd:x≤d:=by omega
      have hxc:x≤x+y-d:=by omega
      have hcross:=BlockIsolation.cross_product_lower d (x+y-d) x hxd hxc
      rw [show d+(x+y-d)=x+y by omega,show x+y-x=y by omega] at hcross
      have hce:ceilPos l d≤x+y-d:=(ceilPos_le_iff hd).mpr (hxy.trans hcross)
      omega

#print axioms fixed_support_lower
#print axioms fixed_support_attains
#print axioms local_pair_minimum
end BlockIsolation.Variable

