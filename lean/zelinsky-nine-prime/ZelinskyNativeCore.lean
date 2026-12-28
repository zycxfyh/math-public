/- Minimal 4.35 port candidate, UNCOMPILED.
   The mathematical definitions/necessary support and even-divisor arguments
   follow Mittal--Newton (arXiv:2612.40701v1), upstream proof reference
   Arnav-M10/conjectures a077a272cc7a640402c6050858fa2ff5c8e76b7a.
   Only the shared facts needed by the nine-prime base case are present.
   All divisor sums and multiplicativity are Mathlib-native. No upstream
   seven/eight-prime numerical witness or full tree build is imported. -/
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

namespace Zelinsky
open Finset ArithmeticFunction

def PrimitiveNonDeficient (n : ℕ) : Prop :=
  0<n ∧ 2*n≤sigma 1 n ∧ ∀ d,d∣n→d<n→sigma 1 d<2*d

abbrev Powers (k : ℕ) := Fin (k+1) → ℕ
def value {k : ℕ} (p a : Powers k) : ℕ := ∏ i,p i ^ a i
def geom (p a : ℕ) : ℕ := ∑ j∈range (a+1),p^j
def sums {k : ℕ} (p a : Powers k) : ℕ := ∏ i,geom (p i) (a i)

theorem sum_formula {k : ℕ} {p : Powers k} (hp : ∀ i,(p i).Prime)
    (inj : Function.Injective p) (a : Powers k) :
    sigma 1 (value p a)=sums p a := by
  unfold value sums
  rw [isMultiplicative_sigma.map_prod]
  · apply prod_congr rfl
    intro i _
    exact sigma_one_apply_prime_pow (hp i)
  · intro i _ j _ hij
    have hc : (p i).Coprime (p j) :=
      (Nat.coprime_primes (hp i) (hp j)).mpr (inj.ne hij)
    exact (hc.pow_left _).pow_right _

theorem geom_identity (p a : ℕ) (hp : 2≤p) :
    geom p a*(p-1)+1=p^(a+1) := by
  have h := geom_sum_mul_add (p-1) (a+1)
  have hback : p-1+1=p := by omega
  simpa only [geom,hback] using h

theorem geom_pos (p a : ℕ) : 0<geom p a := by
  exact Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨0,by simp,by simp⟩

/-- The finite geometric ratio at p is strictly below the infinite
    geometric ratio at any smaller base l>=2. -/
theorem geom_upper_at_lower (p l a : ℕ) (hl : 2≤l) (hlp : l≤p) :
    geom p a*(l-1)<p^a*l := by
  have hp : 2≤p := hl.trans hlp
  have h := geom_identity p a hp
  have hc : p*(l-1)≤l*(p-1) := by
    have hp' : p-1+1=p := by omega
    have hl' : l-1+1=l := by omega
    nlinarith [congrArg (fun x=>p*x) hl',congrArg (fun x=>l*x) hp']
  have hpos : 0<l-1 := by omega
  have hp0 : 0<p-1 := by omega
  have ht : geom p a*(p-1)<p^a*p := by rw [pow_succ] at h; omega
  apply (Nat.mul_lt_mul_right hp0).mp
  calc
    geom p a*(l-1)*(p-1) = geom p a*(p-1)*(l-1) := by ring
    _ < (p^a*p)*(l-1) := Nat.mul_lt_mul_of_pos_right ht hpos
    _ = p^a*(p*(l-1)) := by ring
    _ ≤ p^a*(l*(p-1)) := Nat.mul_le_mul_left _ hc
    _ = p^a*l*(p-1) := by ring

/-- Local projection of upstream's necessary cutoff field only. This is
    not the upstream Survives structure, which also has an unused divisor field. -/
structure Survives {k : ℕ} (p : Powers k) : Prop where
  cutoff (l : Powers k) (lo : ∀ i,2≤l i ∧ l i≤p i) :
    2*(∏ i,(l i-1))<∏ i,l i

theorem necessary {k : ℕ} {p a : Powers k} (hp : ∀ i,(p i).Prime)
    (inj : Function.Injective p) (prim : PrimitiveNonDeficient (value p a))
    (_large : ∀ i,2*(∏ j,p j)≤p i^(a i+1)) : Survives p := by
  constructor
  intro l lo
  have hlocal : ∀ i : Fin (k+1),geom (p i) (a i)*(l i-1)<
      p i^(a i)*l i := fun i => geom_upper_at_lower _ _ _ (lo i).1 (lo i).2
  have hprod := Finset.prod_lt_prod_of_nonempty₀
    (s := (univ : Finset (Fin (k+1))))
    (fun i _ => Nat.mul_pos (geom_pos _ _) (by have := (lo i).1; omega))
    (fun i _=>hlocal i) univ_nonempty
  simp only [prod_mul_distrib] at hprod
  change sums p a * (∏ i,(l i-1)) < value p a * (∏ i,l i) at hprod
  have hnon := prim.2.1
  rw [sum_formula hp inj] at hnon
  by_contra! hbad
  exact hprod.not_ge (calc
    value p a*(∏ i,l i) ≤ value p a*(2*∏ i,(l i-1)) := Nat.mul_le_mul_left _ hbad
    _ = (2*value p a)*(∏ i,(l i-1)) := by ring
    _ ≤ sums p a*(∏ i,(l i-1)) := Nat.mul_le_mul_right _ hnon)

namespace Seven
/-- Cardinality-generic Bernoulli lower bound (no Fin 7 specialization). -/
theorem loss_bound {ι : Type*} (s : Finset ι) (z : ι→ℚ)
    (hz : ∀ i∈s,0≤z i ∧ z i≤1) :
    1-∑ i∈s,z i≤∏ i∈s,(1-z i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hzi:=hz i (mem_insert_self i s)
    have hrest : ∀ j∈s,0≤z j ∧ z j≤1 := fun j hj=>hz j (mem_insert_of_mem hj)
    have hn : 0≤∑ j∈s,z j := sum_nonneg (fun j hj=>(hrest j hj).1)
    rw [sum_insert hi,prod_insert hi]
    have hb := mul_le_mul_of_nonneg_left (ih hrest) (sub_nonneg.mpr hzi.2)
    nlinarith [mul_nonneg hzi.1 hn]

/-- Geometric ratio derived from the natural exact identity. -/
theorem local_ratio (p b : ℕ) (hp : 2≤p) :
    (geom p b : ℚ)/(p:ℚ)^b=(p:ℚ)/((p:ℚ)-1)*(1-1/(p:ℚ)^(b+1)) := by
  have h := congrArg (Nat.cast (R:=ℚ)) (geom_identity p b hp)
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_sub (show 1≤p by omega),
    Nat.cast_pow] at h
  have hp1 : (1:ℚ)<p := by exact_mod_cast (show 1<p by omega)
  rw [pow_succ] at h ⊢
  field_simp [ne_of_gt (show (0:ℚ)<(p:ℚ)-1 by linarith),
    ne_of_gt (show (0:ℚ)<p by linarith)]
  nlinarith [h]
end Seven

namespace SupportBoxes
/-- Even primitive non-deficient counterexample is impossible for at least
    three support primes: 2^a0*p1 is already a proper non-deficient divisor. -/
theorem even_impossible {k : ℕ} {p a : Powers (k+2)}
    (hp : ∀ i,(p i).Prime) (inj : Function.Injective p)
    (even : p 0=2) (pos : ∀ i,0<a i)
    (prim : PrimitiveNonDeficient (value p a))
    (large : ∀ i,2*(∏ j,p j)≤p i^(a i+1)) : False := by
  let b : Powers (k+2) := Fin.cons (a 0) (Fin.cons 1 (fun _=>0))
  have hb (i) : b i≤a i := by
    refine Fin.cases (by simp [b]) (fun j=>?_) i
    refine Fin.cases (by simpa [b] using (show 1≤a 1 from pos 1)) (fun t=>by simp [b]) j
  have hdvd : value p b∣value p a :=
    prod_dvd_prod_of_dvd _ _ (fun i _=>pow_dvd_pow _ (hb i))
  have hlt : value p b<value p a := by
    apply prod_lt_prod₀ (fun i _=>pow_pos (hp i).pos _)
      (fun i _=>Nat.pow_le_pow_right (hp i).pos (hb i))
    exact ⟨2,mem_univ _,pow_lt_pow_right₀ (hp 2).one_lt (pos 2)⟩
  have hdef:=prim.2.2 _ hdvd hlt
  rw [sum_formula hp inj] at hdef
  have hr : (∏ i,p i)≤2^a 0 := by
    have hh:=large 0
    rw [even,pow_succ] at hh
    omega
  have hq : p 1≤2^a 0 :=
    (Finset.single_le_prod (fun i _=>(hp i).pos) (mem_univ (1:Fin (k+2+1)))).trans hr
  have hgeo:=geom_identity 2 (a 0) (by decide)
  norm_num [pow_succ] at hgeo
  have hbval : value p b=2^a 0*p 1 := by
    simp [value,b,Fin.prod_univ_succ,even]
  have hbsum : sums p b=geom 2 (a 0)*(1+p 1) := by
    simp [sums,b,Fin.prod_univ_succ,even,geom,Finset.sum_range_succ]
  rw [hbval,hbsum] at hdef
  nlinarith [congrArg (fun x=>x*p 1) hgeo,(hp 1).pos]
end SupportBoxes

#print axioms sum_formula
#print axioms necessary
#print axioms Seven.local_ratio
#print axioms Seven.loss_bound
#print axioms SupportBoxes.even_impossible
end Zelinsky
