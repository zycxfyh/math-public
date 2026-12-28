/- UNCOMPILED. The original primitive number semantics, not a fabricated support axiom.
   Upstream Arnav-M10/conjectures a077a272cc7a640402c6050858fa2ff5c8e76b7a.
   Reuse generic lemmas only: Bounds, SupportBoxes, Seven.local_ratio, Seven.loss_bound.
   This file does not claim the remaining finite search certificates are checked. -/
import ZelinskyNativeCore
import ZelinskySearchDraft

namespace Zelinsky.NineDraft
open Finset ArithmeticFunction

def radical {k : ℕ} (p : Powers k) : ℕ := ∏ i, p i
def twiceComplement {k : ℕ} (p : Powers k) : ℕ := 2 * ∏ i, (p i - 1)
def supportGap {k : ℕ} (p : Powers k) : ℕ := radical p - twiceComplement p

/-- Exact geometric-product abundance ratio, with arbitrary support cardinality. -/
theorem ratio_identity {k : ℕ} (p b : Powers k) (hp : ∀ i, 2 ≤ p i) :
    (sums p b : ℚ) / (value p b : ℚ) =
      ((∏ i, (p i : ℚ)) / (∏ i, ((p i : ℚ)-1))) *
        ∏ i, (1 - 1 / (p i : ℚ)^(b i+1)) := by
  simp only [sums,value,Nat.cast_prod,Nat.cast_pow,← prod_div_distrib,← prod_mul_distrib]
  exact prod_congr rfl (fun i _ => Seven.local_ratio _ _ (hp i))

/-- Generic strict gap bound. Decrease one exponent, retain the original
    primitive-deficiency obligation and use one weighted plus k ordinary terms. -/
theorem primitive_gap {k : ℕ} {p a : Powers k}
    (prime : ∀ i, (p i).Prime) (inj : Function.Injective p)
    (prim : PrimitiveNonDeficient (value p a)) (pos0 : 0 < a 0)
    (large : ∀ i, 2*radical p ≤ p i^(a i+1)) :
    twiceComplement p < radical p ∧
      2 * supportGap p < p 0 + k := by
  have survive := necessary prime inj prim large
  have hgap : twiceComplement p < radical p :=
    survive.cutoff p (fun i => ⟨(prime i).two_le, le_rfl⟩)
  refine ⟨hgap,?_⟩
  classical
  let b : Powers k := fun i => if i=0 then a i-1 else a i
  have hb0 : b 0+1=a 0 := by simp [b,Nat.sub_add_cancel pos0]
  have hb (i) : b i≤a i := by
    by_cases h:i=0 <;> simp [b,h]
  have hstrict : b 0<a 0 := by simp [b]; omega
  have hdvd : value p b ∣ value p a :=
    prod_dvd_prod_of_dvd _ _ (fun i _ => pow_dvd_pow _ (hb i))
  have hlt : value p b < value p a := by
    apply prod_lt_prod₀ (fun i _ => pow_pos (prime i).pos _)
      (fun i _ => Nat.pow_le_pow_right (prime i).pos (hb i))
    exact ⟨0,mem_univ _,pow_lt_pow_right₀ (prime 0).one_lt hstrict⟩
  have hdef := prim.2.2 _ hdvd hlt
  rw [sum_formula prime inj] at hdef
  let R : ℚ := ∏ i, (p i : ℚ)
  let D : ℚ := ∏ i, ((p i : ℚ)-1)
  let z : Fin (k+1) → ℚ := fun i => 1 / (p i : ℚ)^(b i+1)
  have pf (i) : (1 : ℚ) < p i := by
    exact_mod_cast (prime i).one_lt
  have hR : 0<R := prod_pos (fun i _ => by linarith [pf i])
  have hD : 0<D := prod_pos (fun i _ => by linarith [pf i])
  have hz (i) : 0≤z i ∧ z i≤1 := by
    have hpow : 1 ≤ (p i : ℚ)^(b i+1) := one_le_pow₀ (pf i).le
    exact ⟨div_nonneg zero_le_one (zero_le_one.trans hpow),
      (div_le_one (zero_lt_one.trans_le hpow)).mpr hpow⟩
  have hweight (i) : z i ≤ (if i=0 then (p 0 : ℚ) else 1)/(2*R) := by
    have hlarge : 2*R ≤ (p i : ℚ)^(a i+1) := by
      dsimp [R]; exact_mod_cast large i
    dsimp [z]
    apply (div_le_div_iff₀ (pow_pos (by linarith [pf i]) _) (by positivity)).mpr
    by_cases hi:i=0
    · subst i
      simpa [hb0,pow_succ,mul_comm,mul_left_comm] using hlarge
    · simpa [b,hi] using hlarge
  have hsum := Finset.sum_le_sum (s := (univ : Finset (Fin (k+1))))
    (fun i _ => hweight i)
  have htotal : (∑ i : Fin (k+1), (if i=0 then (p 0 : ℚ) else 1)/(2*R))
      = ((p 0 : ℚ)+k)/(2*R) := by
    simp [Fin.sum_univ_succ,add_div] <;> ring
  rw [htotal] at hsum
  have hlower := Seven.loss_bound univ z (fun i _ => hz i)
  have hratio := ratio_identity p b (fun i => (prime i).two_le)
  have hvalue : 0<value p b := prod_pos (fun i _ => pow_pos (prime i).pos _)
  have hdefRat : (sums p b : ℚ)/(value p b : ℚ)<2 :=
    (div_lt_iff₀ (by exact_mod_cast hvalue : 0<(value p b : ℚ))).mpr
      (by exact_mod_cast hdef)
  rw [hratio] at hdefRat
  change R / D * (∏ i, (1-z i)) < 2 at hdefRat
  rw [div_mul_eq_mul_div, div_lt_iff₀ hD] at hdefRat
  have hscaled := (mul_le_mul_of_nonneg_left hlower hR.le).trans_lt hdefRat
  have hsumScaled := (le_div_iff₀ (show 0<2*R by positivity)).mp hsum
  have hcut : 2*(R-2*D)<(p 0 : ℚ)+k := by nlinarith
  have hcastR : (radical p : ℚ)=R := by simp [radical,R]
  have hcastB : (twiceComplement p : ℚ)=2*D := by
    simp only [twiceComplement,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_prod,D]
    congr 1
    exact prod_congr rfl (fun i _ => by rw [Nat.cast_sub (prime i).one_lt.le,Nat.cast_one])
  rw [← hcastR,← hcastB,← Nat.cast_sub hgap.le] at hcut
  exact_mod_cast hcut

/-- Full factorization bridge to the original arithmetic-function predicate.
    The sorted support comes from n.primeFactors, not from an external generator. -/
theorem original_counterexample_support (n : ℕ) (hn : PrimitiveNonDeficient n)
    (nine : n.primeFactors.card=9)
    (bad : ¬ ∃ p ∈ n.primeFactors,
      p^(n.factorization p+1)<2*∏ q ∈ n.primeFactors,q) :
    ∃ p a : Powers 8,
      (∀ i,(p i).Prime) ∧ StrictMono p ∧ (∀ i,0<a i) ∧
      value p a=n ∧ (∀ i,p i ∈ n.primeFactors) ∧
      (∀ q∈n.primeFactors, ∃ i, p i=q) ∧ PrimitiveNonDeficient (value p a) ∧
      (∀ i,2*radical p≤p i^(a i+1)) ∧ p 0≠2 ∧
      twiceComplement p<radical p ∧ 2*supportGap p<p 0+8 := by
  let e := n.primeFactors.orderIsoOfFin nine
  let p : Powers 8 := fun i => (e i).val
  let a : Powers 8 := fun i => n.factorization (p i)
  have product (f : ℕ → ℕ) : (∏ i,f (p i))=∏ q ∈ n.primeFactors,f q :=
    (e.toEquiv.prod_comp (fun j => f j.val)).trans (prod_coe_sort _ _)
  have prime (i) : (p i).Prime := Nat.prime_of_mem_primeFactors (e i).property
  have pos (i) : 0<a i := (prime i).factorization_pos_of_dvd hn.1.ne'
    (Nat.dvd_of_mem_primeFactors (e i).property)
  have inc : StrictMono p := fun _ _ h => e.strictMono h
  have eqn : value p a=n :=
    (product (fun q => q^n.factorization q)).trans
      (Nat.prod_primeFactors_pow_factorization hn.1.ne').symm
  have prim : PrimitiveNonDeficient (value p a) := eqn ▸ hn
  have large (i) : 2*radical p≤p i^(a i+1) := by
    unfold radical; rw [product (fun q=>q)]
    by_contra! h
    exact bad ⟨p i,(e i).property,h⟩
  have odd : p 0≠2 := fun ev =>
    SupportBoxes.even_impossible (k:=6) prime inc.injective ev pos prim large
  obtain ⟨hgap,hsmall⟩ := primitive_gap prime inc.injective prim (pos 0) large
  refine ⟨p,a,prime,inc,pos,eqn,(fun i => (e i).property),?_,prim,large,odd,hgap,hsmall⟩
  intro q hq
  obtain ⟨i,hi⟩ := e.surjective ⟨q,hq⟩
  exact ⟨i,congrArg Subtype.val hi⟩

/-- Explicit suffix of nine ordered distinct primes: no missing coordinate. -/
def suffix7 (p : Powers 8) : List ℕ := [p 2,p 3,p 4,p 5,p 6,p 7,p 8]
def suffix8 (p : Powers 8) : List ℕ := p 1 :: suffix7 p

theorem suffix7_ordered (p : Powers 8) (hp : ∀ i,(p i).Prime) (inc : StrictMono p) :
    PrimeTail (p 1) (suffix7 p) := by
  simp only [suffix7,PrimeTail]
  exact ⟨inc (by decide),hp _,inc (by decide),hp _,inc (by decide),hp _,
    inc (by decide),hp _,inc (by decide),hp _,inc (by decide),hp _,
    inc (by decide),hp _,True.intro⟩

theorem suffix8_ordered (p : Powers 8) (hp : ∀ i,(p i).Prime) (inc : StrictMono p) :
    PrimeTail (p 0) (suffix8 p) :=
  ⟨inc (by decide),hp 1,suffix7_ordered p hp inc⟩

theorem prefix2_gap (p : Powers 8) (h : twiceComplement p<radical p) :
    Gap (p 0*p 1) (2*(p 0-1)*(p 1-1)) (supportGap p) (suffix7 p) := by
  have eq : radical p=twiceComplement p+supportGap p := by
    unfold supportGap; omega
  simpa [Gap,suffix7,complementProd,radical,twiceComplement,
    Fin.prod_univ_succ,mul_assoc] using eq

theorem prefix1_gap (p : Powers 8) (h : twiceComplement p<radical p) :
    Gap (p 0) (2*(p 0-1)) (supportGap p) (suffix8 p) := by
  exact (gap_cons (p 0) (2*(p 0-1)) (supportGap p) (p 1) (suffix7 p)).mpr (prefix2_gap p h)

#print axioms ratio_identity
#print axioms primitive_gap
#print axioms original_counterexample_support
#print axioms prefix2_gap
end Zelinsky.NineDraft
