import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.NoncommRing
/- New static candidate; no Lean run. Generic finite-dimensional lemma for
   shifted inverse restrictions. No original algebra or F3 requirement here. -/
noncomputable section
namespace P036F3SplitSmallDim
open Module

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
variable [FiniteDimensional F V]

theorem nil_shrink (f : End F V) (n d : ℕ)
    (hn : f^n=0) (hd : finrank F V≤d) : f^d=0 := by
  have h := Module.End.ker_pow_le_ker_pow_finrank f n
  have he := Module.End.ker_pow_eq_ker_pow_finrank_of_le (f:=f) hd
  rw [hn, LinearMap.ker_zero, ←he] at h
  exact LinearMap.ker_eq_top.mp (top_unique h)

theorem high_nil_range_le_one (f : End F V) (n : ℕ)
    (hn : f^(n+1)=0) (hd : finrank F V≤n+1) :
    finrank F (LinearMap.range (f^n))≤1 := by
  by_cases h : f^n=0
  · rw [h,LinearMap.range_zero,finrank_bot]
    omega
  have hi (i : ℕ) (hin : i<n) :
      LinearMap.ker (f^i)<LinearMap.ker (f^(i+1)) := by
    apply lt_of_le_of_ne
    · rw [pow_succ']
      apply LinearMap.ker_le_ker_comp
    · intro he
      have hh := Module.End.ker_pow_constant (f:=f) he (n+1-i)
      have hh' : LinearMap.ker (f^i)=⊤ := by
        rw [show i+(n+1-i)=n+1 by omega,hn,LinearMap.ker_zero] at hh
        exact hh
      have hj := Module.End.ker_pow_constant (f:=f) he (n-i)
      rw [show i+(n-i)=n by omega,hh'] at hj
      exact h (LinearMap.ker_eq_top.mp hj.symm)
  have hk (i : ℕ) (hin : i≤n) : i≤finrank F (LinearMap.ker (f^i)) := by
    induction i with
    | zero => omega
    | succ i ih =>
      have h1 := ih (by omega)
      have h2 := Submodule.finrank_lt_finrank_of_lt (hi i (by omega))
      omega
  have hr := LinearMap.finrank_range_add_finrank_ker (f^n)
  have hkn := hk n (by omega)
  omega

def rest (K : Submodule F V) (C : End F V)
    (h : ∀ x∈K,C x∈K) : End F K :=
  (C.comp K.subtype).codRestrict K (fun x=>h x x.property)

@[simp] theorem rest_apply (K : Submodule F V) (C : End F V)
    (h : ∀ x∈K,C x∈K) (x : K) : ((rest K C h) x : V)=C x := rfl

theorem rest_pow (K : Submodule F V) (C : End F V)
    (h : ∀ x∈K,C x∈K) (n : ℕ) (x : K) :
    (((rest K C h)^n) x : V)=(C^n) x := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ',pow_succ',Module.End.mul_apply,Module.End.mul_apply,rest_apply,ih]

theorem rest_nil (K : Submodule F V) (C : End F V)
    (h : ∀ x∈K,C x∈K) (n : ℕ) (hn : C^n=0) :
    (rest K C h)^n=0 := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  rw [rest_pow,hn]
  rfl

theorem quotient_square_to_zero (K : Submodule F V) (C : End F V)
    (h : ∀ x∈K,C x∈K) (hq : finrank F (V ⧸ K)≤1)
    (h2 : ∀ x,(C^2) x∈K) : ∀ x,C x∈K := by
  let Q : End F (V ⧸ K) := K.mapQ K C (fun x hx=>h x hx)
  have hQ (x : V) : Q (K.mkQ x)=K.mkQ (C x) := rfl
  have hQ2 : Q^2=0 := by
    apply LinearMap.ext
    intro z
    obtain ⟨x,rfl⟩:=K.mkQ_surjective z
    rw [pow_two,Module.End.mul_apply,hQ,hQ,LinearMap.zero_apply]
    rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    simpa [pow_two,Module.End.mul_apply] using h2 x
  have hz : Q=0 := by simpa using nil_shrink Q 2 1 hQ2 hq
  intro x
  have hx := hQ x
  rw [hz,LinearMap.zero_apply,Submodule.mkQ_apply] at hx
  exact (Submodule.Quotient.mk_eq_zero K).mp hx.symm

/-- If 1+R and 1+H are mutual inverses, the ranges of corresponding
    powers of their differences agree. Two needed powers suffice. -/
theorem shifted_inverse (R H : End F V)
    (hp : (1+R)*(1+H)=1) (hm : (1+H)*(1+R)=1) :
    H= -(R*(1+H)) ∧ H^2=R^2*(1+H)^2 := by
  have hR : R*(1+H) + H=0 := by
    calc
      _=(1+R)*(1+H)-1:=by noncomm_ring
      _=0:=by rw [hp,sub_self]
  have hH : H= -(R*(1+H)) := by
    calc
      _=(R*(1+H)+H)-R*(1+H):=by abel
      _=_:=by rw [hR,zero_sub]
  have hc : (1+H)*R=R*(1+H) := by
    calc
      _=(1+H)*(1+R)-(1+H):=by noncomm_ring
      _=1-(1+H):=by rw [hm]
      _=(1+R)*(1+H)-(1+H):=by rw [hp]
      _=_:=by noncomm_ring
  refine ⟨hH,?_⟩
  calc H^2= (-(R*(1+H)))^2 := congrArg (fun x=>x^2) hH
       _=(R*(1+H))*(R*(1+H)):=by noncomm_ring
       _=R*((1+H)*R)*(1+H):=by noncomm_ring
       _=R*(R*(1+H))*(1+H):=by rw [hc]
       _=R^2*(1+H)^2:=by noncomm_ring

/-- Exact remaining dimension issue after the actual whole common-kernel
    theorem. The output line is a submodule of K, so no quotient basis or
    ambient image equivalence is necessary. -/
theorem proper_kernel_cube_line
    (K : Submodule F V) (C D : End F V)
    (hd : finrank F V≤4) (hK : K≠⊤)
    (hc : ∀ x∈K,C x∈K) (hd' : ∀ x∈K,D x∈K)
    (hc2 : ∀ x,(C^2) x∈K) (hd2 : ∀ x,(D^2) x∈K)
    (hc6 : C^6=0)
    (hp : (1+rest K C hc)*(1+rest K D hd')=1)
    (hm : (1+rest K D hd')*(1+rest K C hc)=1) :
    ∃ L : Submodule F K,finrank F L≤1 ∧
      (∀ x:V,∃ z:L,((z:K):V)=(C^3) x) ∧
      (∀ x:V,∃ z:L,((z:K):V)=(D^3) x) := by
  let R := rest K C hc
  let H := rest K D hd'
  obtain ⟨hH,hH2⟩:=shifted_inverse R H hp hm
  have hR6 : R^6=0 := rest_nil K C hc 6 hc6
  have hk := Submodule.finrank_lt hK
  by_cases hsmall : finrank F K≤2
  · have hR2 := nil_shrink R 6 2 hR6 hsmall
    let L:=LinearMap.range R
    refine ⟨L,?_,?_,?_⟩
    · exact high_nil_range_le_one R 1 (by simpa using hR2) (by omega)
    · intro x
      let y:K:=⟨(C^2) x,hc2 x⟩
      refine ⟨⟨R y,⟨y,rfl⟩⟩,?_⟩
      change C ((C^2) x)=(C^3) x
      simp only [pow_succ',Module.End.mul_apply,pow_zero,Module.End.one_apply]
    · intro x
      let y:K:=⟨(D^2) x,hd2 x⟩
      have hz : H y ∈ L := by
        rw [hH,LinearMap.neg_apply,Module.End.mul_apply]
        exact L.neg_mem ⟨(1+H) y,rfl⟩
      refine ⟨⟨H y,hz⟩,?_⟩
      change D ((D^2) x)=(D^3) x
      simp only [pow_succ',Module.End.mul_apply,pow_zero,Module.End.one_apply]
  · have hK3:finrank F K≤3:=by omega
    have hQ:=K.finrank_quotient_add_finrank
    have hQ1:finrank F (V ⧸ K)≤1:=by omega
    have hc1:=quotient_square_to_zero K C hc hQ1 hc2
    have hd1:=quotient_square_to_zero K D hd' hQ1 hd2
    have hR3 := nil_shrink R 6 3 hR6 hK3
    let L:=LinearMap.range (R^2)
    refine ⟨L,?_,?_,?_⟩
    · exact high_nil_range_le_one R 2 (by simpa using hR3) (by omega)
    · intro x
      let y:K:=⟨C x,hc1 x⟩
      refine ⟨⟨(R^2) y,⟨y,rfl⟩⟩,?_⟩
      change (((R^2) y:K):V)=(C^3) x
      rw [rest_pow]
      simp only [y,pow_succ',Module.End.mul_apply,pow_zero,Module.End.one_apply]
    · intro x
      let y:K:=⟨D x,hd1 x⟩
      have hz:(H^2) y∈L:=by
        rw [hH2,Module.End.mul_apply]
        exact ⟨(((1:End F K)+H)^2) y,rfl⟩
      refine ⟨⟨(H^2) y,hz⟩,?_⟩
      change (((H^2) y:K):V)=(D^3) x
      rw [rest_pow]
      simp only [y,pow_succ',Module.End.mul_apply,pow_zero,Module.End.one_apply]
end P036F3SplitSmallDim
