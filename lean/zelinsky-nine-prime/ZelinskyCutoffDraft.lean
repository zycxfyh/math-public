/- UNCOMPILED generic Zelinsky support-gap cutoff.
   Mathematical source: Mittal--Newton arXiv:2612.40701v1 Lemma 3.1,
   Lemma 3.3 and prefix reductions; existing nine-prime RESULT.md.
   Mathlib rational ordered-ring arithmetic, no finite enumeration here. -/
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic
set_option autoImplicit false

namespace Zelinsky

def complementProd (qs : List ℕ) : ℕ := (qs.map (fun q=>q-1)).prod
def Gap (P B g : ℕ) (qs : List ℕ) : Prop := P*qs.prod=B*complementProd qs+g

theorem gap_cons (P B g q : ℕ) (qs : List ℕ) :
    Gap P B g (q::qs) ↔ Gap (P*q) (B*(q-1)) g qs := by
  simp [Gap,complementProd,mul_assoc]

theorem ratSum_nonneg (us : List ℚ) (h : ∀ u∈us,0≤u) : 0≤us.sum := by
  induction us with
  | nil => simp
  | cons u rest ih =>
    have hu := h u (by simp)
    have hr := ih (fun x hx=>h x (by simp [hx]))
    simp only [List.sum_cons]
    linarith

/-- Bernoulli's product lower bound for arbitrary finite corrections.
    No exponent assumption or fixed support cardinality. -/
theorem product_lower_sum (us : List ℚ)
    (hu : ∀ u∈us,0≤u ∧ u≤1) :
    1-us.sum ≤ (us.map (fun u=>1-u)).prod := by
  induction us with
  | nil => simp
  | cons u us ih =>
    have h0 := hu u (by simp)
    have ht : ∀ x∈us,0≤x ∧ x≤1 := fun x hx=>hu x (by simp [hx])
    have hsum := ratSum_nonneg us (fun x hx=>(ht x hx).1)
    have hm := mul_le_mul_of_nonneg_left (ih ht) (show 0≤1-u by linarith)
    have he := mul_nonneg h0.1 hsum
    simp only [List.sum_cons,List.map_cons,List.prod_cons]
    nlinarith

/-- The ordered-product part of the primitive-deficiency gap estimate.
    R*Π(1-u)<B is actual deficiency input; sum control is explicit.
    This is not an assumption that primitive nondeficiency is equivalent to
    a guessed arithmetic predicate. -/
theorem abundance_gap_bound (R B M L : ℚ) (us : List ℚ)
    (hR : 0<R) (hM : 0<M) (hu : ∀ u∈us,0≤u ∧ u≤1)
    (hsum : us.sum≤L/M)
    (hdef : R*(us.map (fun u=>1-u)).prod<B) : M*(R-B)<R*L := by
  have hl := product_lower_sum us hu
  have hlo : 1-L/M≤(us.map (fun u=>1-u)).prod := by linarith
  have hmul := mul_le_mul_of_nonneg_left hlo hR.le
  have hh : R*(1-L/M)<B := hmul.trans_lt hdef
  have hm := mul_lt_mul_of_pos_right hh hM
  have hcancel : (R*(1-L/M))*M=R*M-R*L := by
    field_simp [ne_of_gt hM] <;> ring
  rw [hcancel] at hm
  nlinarith

theorem small_gap_from_minpower (R B M L : ℕ)
    (hR : 0<R) (hg : B<R) (hmin : 2*R≤M)
    (hbound : M*(R-B)<R*L) : 2*(R-B)<L := by
  have hm := Nat.mul_le_mul_right (R-B) hmin
  have h : R*(2*(R-B))<R*L := by
    have he : R*(2*(R-B))=(2*R)*(R-B) := by ring
    rw [he]
    exact lt_of_le_of_lt hm hbound
  exact (Nat.mul_lt_mul_left hR).mp h

theorem correction_product_bounds (us : List ℚ)
    (hu : ∀ u∈us,0≤u ∧ u≤1) :
    0≤(us.map (fun u=>1-u)).prod ∧ (us.map (fun u=>1-u)).prod≤1 := by
  induction us with
  | nil => simp
  | cons u us ih =>
    have h0 := hu u (by simp)
    have ht := ih (fun x hx=>hu x (by simp [hx]))
    simp only [List.map_cons,List.prod_cons]
    exact ⟨mul_nonneg (by linarith) ht.1,
      by nlinarith [mul_nonneg h0.1 ht.1]⟩

theorem correction_product_strict (us : List ℚ)
    (hu : ∀ u∈us,0≤u ∧ u≤1) (hpos : ∃ u∈us,0<u) :
    (us.map (fun u=>1-u)).prod<1 := by
  induction us with
  | nil => obtain ⟨u,hm,_⟩ := hpos; simp at hm
  | cons u rest ih =>
    have h0 := hu u (by simp)
    have ht : ∀ x∈rest,0≤x ∧ x≤1 := fun x hx=>hu x (by simp [hx])
    have hb := correction_product_bounds rest ht
    obtain ⟨x,hx,hxpos⟩ := hpos
    simp only [List.map_cons,List.prod_cons]
    rcases List.mem_cons.mp hx with he | he
    · subst x
      have hmul := mul_le_mul_of_nonneg_left hb.2 (show 0≤1-u by linarith)
      linarith
    · have hstrict := ih ht ⟨x,he,hxpos⟩
      have hmul := mul_le_mul_of_nonneg_right (show 1-u≤1 by linarith) hb.1
      linarith

theorem positive_gap_from_nondeficient (R B : ℚ) (us : List ℚ)
    (hR : 0<R) (hu : ∀ u∈us,0≤u ∧ u≤1)
    (hpos : ∃ u∈us,0<u) (hn : B≤R*(us.map (fun u=>1-u)).prod) : B<R := by
  have h := mul_lt_mul_of_pos_left (correction_product_strict us hu hpos) hR
  simp at h
  exact hn.trans_lt h

/-- Natural version used to compute the strict gap bound once the actual
    primitive-deficiency correction product has been supplied. -/
theorem counterexample_small_gap (R B M L : ℕ) (us : List ℚ)
    (hR : 0<R) (hM : 0<M) (hBR : B<R) (hmin : 2*R≤M)
    (hu : ∀ u∈us,0≤u ∧ u≤1)
    (hsum : us.sum≤(L:ℚ)/(M:ℚ))
    (hdef : (R:ℚ)*(us.map (fun u=>1-u)).prod<(B:ℚ)) : 2*(R-B)<L := by
  have h := abundance_gap_bound (R:ℚ) (B:ℚ) (M:ℚ) (L:ℚ) us
    (by exact_mod_cast hR) (by exact_mod_cast hM) hu hsum hdef
  have hnat : M*(R-B)<R*L := by
    rw [← Nat.cast_sub hBR.le] at h
    exact_mod_cast h
  exact small_gap_from_minpower R B M L hR hBR hmin hnat

def recipSum (qs : List ℕ) : ℚ := (qs.map (fun q : ℕ=>1/(q:ℚ))).sum
def tailRatio (qs : List ℕ) : ℚ := (qs.map (fun q : ℕ=>1-1/(q:ℚ))).prod

theorem ratio_lower (qs : List ℕ) (hq : ∀ q∈qs,2≤q) :
    1-recipSum qs≤tailRatio qs := by
  let us := qs.map (fun q : ℕ=>1/(q:ℚ))
  have hu : ∀ u∈us,0≤u ∧ u≤1 := by
    intro u hm
    obtain ⟨q,hqm,he⟩ := List.mem_map.mp hm
    subst u
    have hq2 : (2:ℚ)≤(q:ℚ) := by exact_mod_cast hq q hqm
    constructor
    · positivity
    · apply (div_le_iff₀ (show (0:ℚ)<q by linarith)).mpr
      linarith
  have h := product_lower_sum us hu
  simpa only [us,recipSum,tailRatio,List.map_map,Function.comp_def] using h

theorem recip_sum_upper (qs : List ℕ) (v : ℕ) (hv : 0<v)
    (hq : ∀ q∈qs,v≤q) : recipSum qs≤(qs.length:ℚ)/(v:ℚ) := by
  induction qs with
  | nil => simp [recipSum]
  | cons q qs ih =>
    have hqv := hq q (by simp)
    have hvq : (v:ℚ)≤(q:ℚ) := by exact_mod_cast hqv
    have hv' : (0:ℚ)<v := by exact_mod_cast hv
    have hq' : (0:ℚ)<q := lt_of_lt_of_le hv' hvq
    have hfirst : 1/(q:ℚ)≤1/(v:ℚ) :=
      (div_le_div_iff₀ hq' hv').mpr (by simpa using hvq)
    have ht := ih (fun x hx=>hq x (by simp [hx]))
    simp only [recipSum,List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one] at *
    rw [add_div]
    linarith

theorem primeProduct_pos (qs : List ℕ) (hq : ∀ q∈qs,2≤q) : 0<qs.prod := by
  induction qs with
  | nil => simp
  | cons q qs ih =>
    have hq' : 0<q := by have h := hq q (by simp); omega
    exact Nat.mul_pos hq' (ih (fun r hr=>hq r (by simp [hr])))

theorem tailRatio_exact (qs : List ℕ) (hq : ∀ q∈qs,2≤q) :
    (qs.prod:ℚ)*tailRatio qs=(complementProd qs:ℚ) := by
  induction qs with
  | nil => simp [tailRatio,complementProd]
  | cons q qs ih =>
    have hq2 := hq q (by simp)
    have hqpos : (0:ℚ)<q := by exact_mod_cast (show 0<q by omega)
    have hqne : (q:ℚ)≠0 := ne_of_gt hqpos
    have ht := ih (fun r hr=>hq r (by simp [hr]))
    have he : (q:ℚ)*(1-1/(q:ℚ))=(q:ℚ)-1 := by
      field_simp [hqne] <;> ring
    change ((q*qs.prod:ℕ):ℚ)*((1-1/(q:ℚ))*tailRatio qs) =
      (((q-1)*complementProd qs:ℕ):ℚ)
    simp only [Nat.cast_mul,Nat.cast_sub (show 1≤q by omega),Nat.cast_one]
    calc
      _ = ((q:ℚ)*(1-1/(q:ℚ)))*((qs.prod:ℚ)*tailRatio qs) := by ring
      _ = ((q:ℚ)-1)*(complementProd qs:ℚ) := by rw [he,ht]

/-- The strict natural cutoff A*v<r*B, A=B-P. All remaining factors at
    least v; exact positive gap at the final support. This is independent of
    k=7,8,9. -/
theorem abundance_cutoff (P B g v : ℕ) (qs : List ℕ)
    (hPB : P<B) (hg : 0<g) (hv : 2≤v) (hq : ∀ q∈qs,v≤q)
    (hgap : Gap P B g qs) : (B-P)*v<qs.length*B := by
  have hq2 : ∀ q∈qs,2≤q := fun q hq' => hv.trans (hq q hq')
  have hprod : (0:ℚ)<qs.prod := by exact_mod_cast primeProduct_pos qs hq2
  have hB : (0:ℚ)<B := by exact_mod_cast (show 0<B by omega)
  have hg' : (0:ℚ)<g := by exact_mod_cast hg
  have hv' : (0:ℚ)<v := by exact_mod_cast (show 0<v by omega)
  have hgap' : (P:ℚ)*(qs.prod:ℚ)=(B:ℚ)*(complementProd qs:ℚ)+(g:ℚ) := by
    unfold Gap at hgap
    exact_mod_cast hgap
  rw [← tailRatio_exact qs hq2] at hgap'
  have hratio : (B:ℚ)*tailRatio qs<(P:ℚ) := by
    apply (mul_lt_mul_iff_right₀ hprod).mp
    nlinarith
  have hsum := recip_sum_upper qs v (by omega) hq
  have hlow := ratio_lower qs hq2
  have h1 : 1-(qs.length:ℚ)/(v:ℚ)≤tailRatio qs := by linarith
  have h2 := (mul_le_mul_of_nonneg_left h1 hB.le).trans_lt hratio
  have h3 := mul_lt_mul_of_pos_right h2 hv'
  have hcancel : ((B:ℚ)*(1-(qs.length:ℚ)/(v:ℚ)))*(v:ℚ) =
      (B:ℚ)*(v:ℚ)-(qs.length:ℚ)*(B:ℚ) := by
    field_simp [ne_of_gt hv'] <;> ring
  rw [hcancel] at h3
  have hfinal : ((B-P:ℕ):ℚ)*(v:ℚ)<(qs.length:ℚ)*(B:ℚ) := by
    rw [Nat.cast_sub hPB.le]
    nlinarith
  exact_mod_cast hfinal

theorem complement_le (qs : List ℕ) (hq : ∀ q∈qs,2≤q) :
    complementProd qs≤qs.prod := by
  induction qs with
  | nil => simp [complementProd]
  | cons q qs ih =>
    change (q-1)*complementProd qs≤q*qs.prod
    exact Nat.mul_le_mul (by omega) (ih (fun r hr=>hq r (by simp [hr])))

theorem complement_lt (q : ℕ) (qs : List ℕ) (hq : ∀ r∈q::qs,2≤r) :
    complementProd (q::qs)<(q::qs).prod := by
  have htail : ∀ r∈qs,2≤r := fun r hr=>hq r (by simp [hr])
  have hp := primeProduct_pos qs htail
  have hl := complement_le qs htail
  have hq' := hq q (by simp)
  change (q-1)*complementProd qs<q*qs.prod
  calc
    _ ≤ (q-1)*qs.prod := Nat.mul_le_mul_left _ hl
    _ < _ := Nat.mul_lt_mul_of_pos_right (by omega) hp

/-- A nonempty remaining support with target 0<g<B forces proper prefix
    deficiency P<B. Otherwise even its first append contributes at least B
    to the final gap. -/
theorem prefix_deficient (P B g : ℕ) (q : ℕ) (qs : List ℕ)
    (hgB : g<B) (hq : ∀ r∈q::qs,2≤r) (hgap : Gap P B g (q::qs)) : P<B := by
  by_contra h
  have hPB : B≤P := by omega
  have hlt := complement_lt q qs hq
  have hmul : B*complementProd (q::qs)+B≤P*(q::qs).prod := by
    calc
      _ = B*(complementProd (q::qs)+1) := by ring
      _ ≤ P*(q::qs).prod := Nat.mul_le_mul hPB (by omega)
  unfold Gap at hgap
  omega

theorem prefix_gcd_dvd (P B g : ℕ) (qs : List ℕ) (h : Gap P B g qs) :
    Nat.gcd P B ∣ g := by
  have hp : Nat.gcd P B ∣ P*qs.prod := dvd_mul_of_dvd_left (Nat.gcd_dvd_left P B) _
  have hb : Nat.gcd P B ∣ B*complementProd qs :=
    dvd_mul_of_dvd_left (Nat.gcd_dvd_right P B) _
  have hd := Nat.dvd_sub hp hb
  unfold Gap at h
  rw [h] at hd
  simpa using hd

theorem proper_next_lower (P B q : ℕ) (hPB : P<B) (hq : 1≤q)
    (hnext : P*q<B*(q-1)) : B<(B-P)*q := by
  have hsplit : B=P+(B-P) := by omega
  have he1 : B*q=B*(q-1)+B := by
    calc
      B*q = B*((q-1)+1) := by rw [Nat.sub_add_cancel hq]
      _ = _ := by ring
  have he2 : B*q=P*q+(B-P)*q := by
    calc
      B*q=(P+(B-P))*q := congrArg (fun x : ℕ=>x*q) hsplit
      _ = _ := by ring
  omega

/-- Last-prime equality avoids a search of the final interval. -/
theorem final_prime_equation (P B g q : ℕ) (hPB : P<B) (hq : 1≤q)
    (hgap : Gap P B g [q]) : (B-P)*q+g=B := by
  have he1 : B*q=B*(q-1)+B := by
    calc
      B*q=B*((q-1)+1) := by rw [Nat.sub_add_cancel hq]
      _ = _ := by ring
  have he2 : B*q=P*q+(B-P)*q := by
    calc
      B*q=(P+(B-P))*q := congrArg (fun x : ℕ=>x*q) (by omega)
      _ = _ := by ring
  have hg : P*q=B*(q-1)+g := by simpa [Gap,complementProd] using hgap
  omega

/-- Last-two-factor identity in integers, with no positivity or primality
    hidden. Factor enumeration must still be complete to close a support. -/
theorem last_two_identity (P B g x y : ℤ)
    (hgap : P*x*y-B*(x-1)*(y-1)=g) :
    ((B-P)*x-B)*((B-P)*y-B)=B*P-(B-P)*g := by
  linear_combination -(B-P)*hgap

theorem last_two_iff (P B g x y : ℤ) (hA : B-P≠0) :
    P*x*y-B*(x-1)*(y-1)=g ↔
      ((B-P)*x-B)*((B-P)*y-B)=B*P-(B-P)*g := by
  constructor
  · exact last_two_identity P B g x y
  · intro h
    have he : (B-P)*(P*x*y-B*(x-1)*(y-1)-g)=0 := by linear_combination -h
    exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hA)

#print axioms product_lower_sum
#print axioms abundance_gap_bound
#print axioms small_gap_from_minpower
#print axioms correction_product_strict
#print axioms positive_gap_from_nondeficient
#print axioms counterexample_small_gap
#print axioms abundance_cutoff
#print axioms prefix_deficient
#print axioms prefix_gcd_dvd
#print axioms proper_next_lower
#print axioms final_prime_equation
#print axioms last_two_iff
end Zelinsky
