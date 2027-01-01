module

public import P032TaylorCore
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic

@[expose] public section
noncomputable section
namespace P032Taylor

section Localization

variable {R S : Type} [CommRing R] [CommRing S]

/-- Clear a common denominator for three arbitrary coordinates. -/
theorem commonDen (M : Submonoid R) [Algebra R S] [IsLocalization M S] (a b c : S) :
    ∃ (A B C : R) (d e : S), d*e=1 ∧ a*d=algebraMap R S A ∧
      b*d=algebraMap R S B ∧ c*d=algebraMap R S C := by
  let i := algebraMap R S
  obtain ⟨⟨A,A'⟩,ha⟩ := IsLocalization.surj M a
  obtain ⟨⟨B,B'⟩,hb⟩ := IsLocalization.surj M b
  obtain ⟨⟨C,C'⟩,hc⟩ := IsLocalization.surj M c
  change a*i A'=i A at ha
  change b*i B'=i B at hb
  change c*i C'=i C at hc
  obtain ⟨e,he⟩ := isUnit_iff_exists_inv.mp (IsLocalization.map_units S (A'*B'*C' : M))
  change i (A'.val*B'.val*C'.val) * e = 1 at he
  rw [map_mul, map_mul] at he
  refine ⟨A*B'.val*C'.val,B*A'.val*C'.val,C*A'.val*B'.val,i A'*i B'*i C',e,he,?_,?_,?_⟩
  · change a*_ = i _
    rw [map_mul,map_mul,← ha]
    ring1
  · change b*_ = i _
    rw [map_mul,map_mul,← hb]
    ring1
  · change c*_ = i _
    rw [map_mul,map_mul,← hc]
    ring1

theorem regular_localize (M : Submonoid R) [Algebra R S] [IsLocalization M S]
    (inj : Function.Injective (algebraMap R S)) {x y z : R} (h : Regular x y z) :
    Regular (algebraMap R S x) (algebraMap R S y) (algebraMap R S z) := by
  let i := algebraMap R S
  refine ⟨fun e => h.xne (inj (e.trans (map_zero i).symm)),
    fun e => h.yne (inj (e.trans (map_zero i).symm)), ?_, ?_⟩
  · intro a b hab
    obtain ⟨A,B,_,d,e,hde,ha,hb,_⟩ := commonDen M a b 0
    have eq : y*B=x*A := inj (by
      rw [map_mul,map_mul,← hb,← ha,← mul_assoc,← mul_assoc,hab])
    obtain ⟨t,ht⟩ := h.modX A B eq
    exact ⟨i t*e, by
      calc b = b*(d*e) := by rw [hde,mul_one]
           _ = _ := by rw [← mul_assoc,hb,ht,map_mul,mul_assoc]⟩
  · intro a b c hab
    obtain ⟨A,B,C,d,e,hde,ha,hb,hc⟩ := commonDen M a b c
    have eq : z*C=x*A+y*B := inj (by
      rw [map_add,map_mul,map_mul,map_mul,← hc,← ha,← hb,
          ← mul_assoc,← mul_assoc,← mul_assoc,hab,add_mul])
    obtain ⟨u,v,ht⟩ := h.modXY A B C eq
    exact ⟨i u*e,i v*e, by
      calc c = c*(d*e) := by rw [hde,mul_one]
           _ = _ := by rw [← mul_assoc,hc,ht,map_add,map_mul,map_mul,add_mul,mul_assoc,mul_assoc]⟩

end Localization

namespace Origin

open MvPolynomial
abbrev P := MvPolynomial (Fin 3) ℚ
abbrev Xp (i : Fin 3) := (X i : P)

def erase (i j : Fin 3) : P →+* P :=
  eval₂Hom C (fun n => if n=i ∨ n=j then 0 else X n)

theorem erase_X (i j n : Fin 3) :
    erase i j (Xp n) = if n=i ∨ n=j then 0 else Xp n :=
  eval₂Hom_X' _ _ _

theorem remainder (i j : Fin 3) (p : P) :
    ∃ a b : P, p = erase i j p + Xp i*a + Xp j*b := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    refine ⟨0,0,?_⟩
    simp [erase,eval₂Hom_C]
  | add p q hp hq =>
    obtain ⟨a,b,ha⟩ := hp
    obtain ⟨c,d,hc⟩ := hq
    refine ⟨a+c,b+d,?_⟩
    rw [map_add]
    calc p+q = _ := congrArg₂ (· + ·) ha hc
         _ = _ := by ring1
  | mul_X p n hp =>
    change ∃ a b, p * Xp n = erase i j (p * Xp n) + Xp i*a + Xp j*b
    rw [map_mul,erase_X]
    by_cases hn : n=i ∨ n=j
    · rw [ite_eq_left hn]
      rcases hn with rfl|rfl
      · exact ⟨p,0,by ring1⟩
      · exact ⟨0,p,by ring1⟩
    · obtain ⟨a,b,ha⟩ := hp
      refine ⟨a*Xp n,b*Xp n,?_⟩
      rw [ite_eq_right hn]
      calc p * Xp n = _ := congrArg (· * Xp n) ha
           _ = _ := by ring1

theorem poly_regular : Regular (Xp 0) (Xp 1) (Xp 2) := by
  refine ⟨X_ne_zero _, X_ne_zero _, ?_, ?_⟩
  · intro a b h
    have hz := congrArg (erase 0 0) h
    rw [map_mul,map_mul,erase_X,erase_X,ite_eq_right (by decide),ite_eq_left (by decide),
        zero_mul] at hz
    have hb : erase 0 0 b=0 := (mul_eq_zero.mp hz).resolve_left (X_ne_zero _)
    obtain ⟨u,v,hv⟩ := remainder 0 0 b
    exact ⟨u+v,by rw [hb,zero_add,← mul_add] at hv; exact hv⟩
  · intro a b c h
    have hz := congrArg (erase 0 1) h
    rw [map_add,map_mul,map_mul,map_mul,erase_X,erase_X,erase_X,ite_eq_right (by decide),
        ite_eq_left (by decide),ite_eq_left (by decide),zero_mul,zero_mul,add_zero] at hz
    have hc : erase 0 1 c=0 := (mul_eq_zero.mp hz).resolve_left (X_ne_zero _)
    obtain ⟨u,v,hv⟩ := remainder 0 1 c
    exact ⟨u,v,by rw [hc,zero_add] at hv; exact hv⟩

def origin : P →+* ℚ := eval (fun _ => 0)
abbrev prime : Ideal P := RingHom.ker origin
instance prime_isPrime : prime.IsPrime := RingHom.ker_isPrime origin
abbrev Local := Localization.AtPrime prime
abbrev Xloc (i : Fin 3) := algebraMap P Local (Xp i)

theorem local_regular : Regular (Xloc 0) (Xloc 1) (Xloc 2) :=
  regular_localize prime.primeCompl
    (IsLocalization.injective Local prime.primeCompl_le_nonZeroDivisors) poly_regular

theorem residue_var (j : Fin 3) : IsLocalRing.residue Local (Xloc j)=0 := by
  rw [IsLocalRing.residue_eq_zero_iff]
  exact (IsLocalization.AtPrime.to_map_mem_maximal_iff Local prime (Xp j)).mpr
    (show origin (Xp j)=0 from eval_X (f:=fun _ => 0) j)

end Origin

open Origin in
theorem rational_local_obstruction :
    ¬ Nonempty (UnaryLifts (IsLocalRing.residue Local) (Xloc 0) (Xloc 1) (Xloc 2)) :=
  no_unary_lifts local_regular _ (residue_var 0) (residue_var 1)


namespace Origin

def equations : Ideal Local :=
  Ideal.span {Xloc 0 ^ 2, Xloc 1 ^ 2, Xloc 0 * Xloc 1 * Xloc 2}

abbrev Target := Local ⧸ equations
def quotient : Local →+* Target := Ideal.Quotient.mk equations

theorem quotient_surjective : Function.Surjective quotient :=
  Ideal.Quotient.mk_surjective

theorem exact₀ (r : Local) :
    quotient r = 0 ↔ ∃ a, D₁ (Xloc 0) (Xloc 1) (Xloc 2) a = r := by
  rw [quotient,Ideal.Quotient.eq_zero_iff_mem,equations,Ideal.mem_span_insert]
  constructor
  · rintro ⟨a,t,ht,rfl⟩
    rw [Ideal.mem_span_insert] at ht
    obtain ⟨b,s,hs,rfl⟩ := ht
    rw [Ideal.mem_span_singleton'] at hs
    obtain ⟨c,rfl⟩ := hs
    exact ⟨(a,b,c),by simp only [D₁]; ring1⟩
  · rintro ⟨⟨a,b,c⟩,rfl⟩
    refine ⟨a,b * Xloc 1 ^ 2 + c * (Xloc 0 * Xloc 1 * Xloc 2),?_,by simp only [D₁]; ring1⟩
    rw [Ideal.mem_span_insert]
    exact ⟨b,_,Ideal.mem_span_singleton'.mpr ⟨c,rfl⟩,rfl⟩

theorem equations_proper : equations ≠ ⊤ := by
  intro h
  have e : quotient 1=0 := Ideal.Quotient.eq_zero_iff_mem.mpr (by rw [h]; trivial)
  obtain ⟨a,ha⟩ := (exact₀ 1).mp e
  have hm := (minimal (IsLocalRing.residue Local) (Xloc 0) (Xloc 1) (Xloc 2)
    (residue_var 0) (residue_var 1) (residue_var 2)).1 a
  rw [ha,map_one] at hm
  exact one_ne_zero hm

/-- Positive exactness and the augmentation over the specified local quotient. -/
theorem rational_resolution :
    let x := Xloc 0
    let y := Xloc 1
    let z := Xloc 2
    Function.Surjective quotient ∧
    (∀ r, quotient r=0 ↔ ∃ a, D₁ x y z a=r) ∧
    (∀ a, D₁ x y z a=0 ↔ ∃ b, D₂ x y z b=a) ∧
    (∀ b, D₂ x y z b=0 ↔ ∃ t, D₃ x y z t=b) ∧ Function.Injective (D₃ x y z) :=
  ⟨quotient_surjective,exact₀,exact₁ local_regular,exact₂ local_regular,exact₃ local_regular⟩

end Origin

end P032Taylor
