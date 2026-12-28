import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.List.Sort
import Mathlib.Tactic

/-! Erdős 938 finite interval qualification, proof-source draft (UNCOMPILED).
    This explicit positive predicate matches the mathematical definition
    stated in FormalConjectures/ErdosProblems/938.lean. It is not the open
    finiteness theorem, and no current compile/axiom audit is claimed. -/
namespace Erdos938Finite

open Finset

def Powerful (n : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ n → p^2 ∣ n

def point (a b : ℕ) : ℕ := a^2*b^3

theorem exponent_not_one {n : ℕ} (hn : n≠0) (h : Powerful n) (p : ℕ) :
    n.factorization p ≠ 1 := by
  intro eq
  by_cases hp : p.Prime
  · have hd : p ∣ n := (hp.dvd_iff_one_le_factorization hn).mpr (by omega)
    have htwo := (hp.pow_dvd_iff_le_factorization hn).mp (h p hp hd)
    omega
  · rw [Nat.factorization_eq_zero_of_not_prime n hp] at eq
    omega

def evenPart (e : ℕ) : ℕ := (e-3*(e%2))/2

theorem split_exponent {e : ℕ} (h : e≠1) :
    2*evenPart e + 3*(e%2) = e := by
  unfold evenPart
  omega

theorem point_factorization {a b : ℕ} (ha : a≠0) (hb : b≠0) (p : ℕ) :
    (point a b).factorization p = 2*a.factorization p + 3*b.factorization p := by
  simp [point, Nat.factorization_mul (pow_ne_zero _ ha) (pow_ne_zero _ hb),
    Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply, nsmul_eq_mul]

theorem point_powerful {a b : ℕ} (ha : a≠0) (hb : b≠0) : Powerful (point a b) := by
  intro p hp hd
  have hn : point a b ≠ 0 := by simp [point,ha,hb]
  have hpos := (hp.dvd_iff_one_le_factorization hn).mp hd
  apply (hp.pow_dvd_iff_le_factorization hn).mpr
  rw [point_factorization ha hb p] at *
  omega

theorem powerful_representation {n : ℕ} (hn : n≠0) (h : Powerful n) :
    ∃ a b : ℕ, 0<a ∧ 0<b ∧ Squarefree b ∧ point a b = n := by
  classical
  let fa : ℕ →₀ ℕ := n.factorization.mapRange evenPart (by decide)
  let fb : ℕ →₀ ℕ := n.factorization.mapRange (fun e => e%2) (by decide)
  have hpa : ∀ p∈fa.support, p.Prime := by
    intro p hp
    by_contra hnprime
    have hz := Nat.factorization_eq_zero_of_not_prime n hnprime
    have hzero : fa p=0 := by simp [fa,hz,evenPart]
    exact (Finsupp.mem_support_iff.mp hp) hzero
  have hpb : ∀ p∈fb.support, p.Prime := by
    intro p hp
    by_contra hnprime
    have hz := Nat.factorization_eq_zero_of_not_prime n hnprime
    have hzero : fb p=0 := by simp [fb,hz]
    exact (Finsupp.mem_support_iff.mp hp) hzero
  let a : ℕ := fa.prod (fun p e => p^e)
  let b : ℕ := fb.prod (fun p e => p^e)
  have ha : 0<a := by
    unfold a Finsupp.prod
    exact Finset.prod_pos fun p hp => pow_pos (hpa p hp).pos _
  have hb : 0<b := by
    unfold b Finsupp.prod
    exact Finset.prod_pos fun p hp => pow_pos (hpb p hp).pos _
  have hfa : a.factorization=fa := Nat.factorization_prod_pow_eq_self hpa
  have hfb : b.factorization=fb := Nat.factorization_prod_pow_eq_self hpb
  have hsf : Squarefree b := Nat.squarefree_of_factorization_le_one hb.ne' (fun p => by
    rw [hfb]
    simp [fb]
    omega)
  refine ⟨a,b,ha,hb,hsf,?_⟩
  apply Nat.eq_of_factorization_eq (by simp [point,ha.ne',hb.ne']) hn
  intro p
  rw [point_factorization ha.ne' hb.ne',hfa,hfb]
  simpa [fa,fb] using split_exponent (exponent_not_one hn h p)

theorem representation_unique {a b c d : ℕ}
    (ha : a≠0) (hb : b≠0) (hc : c≠0) (hd : d≠0)
    (hsb : Squarefree b) (hsd : Squarefree d)
    (eq : point a b = point c d) : a=c ∧ b=d := by
  have exp (p : ℕ) : 2*a.factorization p + 3*b.factorization p =
      2*c.factorization p + 3*d.factorization p := by
    rw [← point_factorization ha hb p, ← point_factorization hc hd p, eq]
  have he (p : ℕ) : a.factorization p=c.factorization p ∧ b.factorization p=d.factorization p := by
    have h1 := hsb.natFactorization_le_one p
    have h2 := hsd.natFactorization_le_one p
    have h3 := exp p
    omega
  exact ⟨Nat.eq_of_factorization_eq ha hc (fun p => (he p).1),
    Nat.eq_of_factorization_eq hb hd (fun p => (he p).2)⟩

theorem point_mono_left (b : ℕ) : Monotone (fun a => point a b) := by
  intro a c h
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h _)

theorem point_mono_right (a : ℕ) : Monotone (point a) := by
  intro b d h
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)

/- A checked root bracket, in positive integer domain v≥first. It is enough
   to validate the four endpoint inequalities, not trust a floor-root
   implementation or iterate the whole range. Empty brackets allowed. -/
def bracketOK (f : ℕ→ℕ) (L U first lo hi : ℕ) : Bool :=
  decide (first≤lo ∧ L≤f lo ∧ (lo=first ∨ f (lo-1)<L) ∧
    f hi≤U ∧ U<f (hi+1))

theorem bracket_first {f : ℕ→ℕ} {L U first lo hi : ℕ}
    (ok : bracketOK f L U first lo hi=true) : first≤lo := by
  have h : first≤lo ∧ L≤f lo ∧ (lo=first ∨ f (lo-1)<L) ∧
      f hi≤U ∧ U<f (hi+1) := of_decide_eq_true ok
  exact h.1

theorem bracket_sound {f : ℕ→ℕ} (mono : Monotone f)
    {L U first lo hi v : ℕ} (ok : bracketOK f L U first lo hi=true) (hv : first≤v) :
    (L≤f v ∧ f v≤U) ↔ (lo≤v ∧ v≤hi) := by
  have h : first≤lo ∧ L≤f lo ∧ (lo=first ∨ f (lo-1)<L) ∧
      f hi≤U ∧ U<f (hi+1) := of_decide_eq_true ok
  constructor
  · intro hw
    refine ⟨?_,?_⟩
    · by_contra! bad
      rcases h.2.2.1 with eq|lt
      · omega
      · have le : v≤lo-1 := by omega
        have := mono le
        omega
    · by_contra! bad
      have le : hi+1≤v := by omega
      have := mono le
      omega
  · intro hw
    exact ⟨h.2.1.trans (mono hw.1),(mono hw.2).trans h.2.2.2.1⟩

/-- Hyperbola split: if b>B, only a≤A need be considered. -/
theorem split_cover {U A B a b : ℕ} (cut : U<point (A+1) (B+1))
    (h : point a b≤U) : b≤B ∨ a≤A := by
  by_contra! bad
  have h1 := point_mono_left (B+1) (show A+1≤a by omega)
  have h2 := point_mono_right a (show B+1≤b by omega)
  exact (not_lt_of_ge (h1.trans (h2.trans h))) cut

/- Both axes require exact inclusive integer endpoints and a dense row index.
   The a-side starts at B+1, so the two partitions are disjoint. -/
structure Bounds where
  lo : ℕ
  hi : ℕ

def rowsB (B : ℕ) : List ℕ := List.range' 1 B
def rowsA (A : ℕ) : List ℕ := List.range' 1 A

def bValues (b : ℕ) (q : Bounds) : List ℕ :=
  if Squarefree b then (List.range' q.lo (q.hi+1-q.lo)).map (fun a => point a b)
  else []

def aValues (B a : ℕ) (q : Bounds) : List ℕ :=
  ((List.range' q.lo (q.hi+1-q.lo)).filter (fun b => decide (Squarefree b))).map (point a)

def values (A B : ℕ) (rb ra : ℕ→Bounds) : List ℕ :=
  (rowsB B).flatMap (fun b => bValues b (rb b)) ++
  (rowsA A).flatMap (fun a => aValues B a (ra a))

theorem range_mem {lo hi x : ℕ} :
    x∈List.range' lo (hi+1-lo) ↔ lo≤x ∧ x≤hi := by
  simp only [List.mem_range'_1]
  omega

theorem mem_values_iff {L U A B : ℕ} {rb ra : ℕ→Bounds}
    (hL : 0<L)
    (cut : U<point (A+1) (B+1))
    (hB : ∀ b, 1≤b → b≤B →
      bracketOK (fun a => point a b) L U 1 (rb b).lo (rb b).hi = true)
    (hA : ∀ a, 1≤a → a≤A →
      bracketOK (point a) L U (B+1) (ra a).lo (ra a).hi = true)
    (n : ℕ) :
    n∈values A B rb ra ↔ L≤n ∧ n≤U ∧ Powerful n := by
  constructor
  · intro hn
    simp only [values, List.mem_append, List.mem_flatMap] at hn
    rcases hn with ⟨b,hb,hn⟩ | ⟨a,ha,hn⟩
    · have hb' : 1≤b ∧ b≤B := by
        simp only [rowsB,List.mem_range'_1] at hb
        omega
      unfold bValues at hn
      split at hn
      · rename_i hsf
        obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hn
        have hq := range_mem.mp ha
        have a1 : 1≤a := by
          have z := bracket_first (hB b hb'.1 hb'.2)
          exact z.trans hq.1
        have hw := (bracket_sound (point_mono_left b) (hB b hb'.1 hb'.2) a1).mpr hq
        exact ⟨hw.1,hw.2,point_powerful (by omega) (by omega)⟩
      · simp at hn
    · have ha' : 1≤a ∧ a≤A := by
        simp only [rowsA,List.mem_range'_1] at ha
        omega
      simp only [aValues,List.mem_map,List.mem_filter,decide_eq_true_eq] at hn
      obtain ⟨b,⟨hm,hsf⟩,rfl⟩ := hn
      have hq := range_mem.mp hm
      have b1 : B+1≤b := by
        have z := bracket_first (hA a ha'.1 ha'.2)
        exact z.trans hq.1
      have hw := (bracket_sound (point_mono_right a) (hA a ha'.1 ha'.2) b1).mpr hq
      exact ⟨hw.1,hw.2,point_powerful (by omega) (by omega)⟩
  · intro hn
    obtain ⟨a,b,ha,hb,hsf,rfl⟩ := powerful_representation (by omega : n≠0) hn.2.2
    have bounds : L≤point a b ∧ point a b≤U := ⟨hn.1,hn.2.1⟩
    rcases split_cover cut hn.2.1 with hbB | haA
    · apply List.mem_append.mpr
      left
      apply List.mem_flatMap.mpr
      refine ⟨b,?_,?_⟩
      · simp only [rowsB,List.mem_range'_1]; omega
      · unfold bValues
        rw [if_pos hsf]
        exact List.mem_map.mpr ⟨a,range_mem.mpr ((bracket_sound
          (point_mono_left b) (hB b (by omega) hbB) (by omega)).mp bounds),rfl⟩
    · by_cases hbB : b≤B
      · apply List.mem_append.mpr
        left
        apply List.mem_flatMap.mpr
        refine ⟨b,?_,?_⟩
        · simp only [rowsB,List.mem_range'_1]; omega
        · unfold bValues
          rw [if_pos hsf]
          exact List.mem_map.mpr ⟨a,range_mem.mpr ((bracket_sound
            (point_mono_left b) (hB b (by omega) hbB) (by omega)).mp bounds),rfl⟩
      · apply List.mem_append.mpr
        right
        apply List.mem_flatMap.mpr
        refine ⟨a,?_,?_⟩
        · simp only [rowsA,List.mem_range'_1]; omega
        · unfold aValues
          exact List.mem_map.mpr ⟨b,List.mem_filter.mpr ⟨range_mem.mpr
            ((bracket_sound (point_mono_right a) (hA a (by omega) haA) (by omega)).mp bounds),
            by simpa using hsf⟩,rfl⟩

/- Chunk certificate: an external sorted candidate must equal the native
   mergeSort of the mathematically complete interval enumeration, or supply
   a proved permutation via a staged merge. Do not trust a count alone. -/
theorem sorted_membership {L U A B : ℕ} {rb ra : ℕ→Bounds} {xs : List ℕ}
    (hL : 0<L) (cut : U<point (A+1) (B+1))
    (hB : ∀ b, 1≤b → b≤B →
      bracketOK (fun a => point a b) L U 1 (rb b).lo (rb b).hi = true)
    (hA : ∀ a, 1≤a → a≤A →
      bracketOK (point a) L U (B+1) (ra a).lo (ra a).hi = true)
    (perm : xs.Perm (values A B rb ra)) (n : ℕ) :
    n∈xs ↔ L≤n ∧ n≤U ∧ Powerful n := by
  exact perm.mem_iff.trans (mem_values_iff hL cut hB hA n)

theorem native_sort_perm (A B : ℕ) (rb ra : ℕ→Bounds) :
    ((values A B rb ra).mergeSort (fun a b => decide (a≤b))).Perm (values A B rb ra) :=
  List.mergeSort_perm _ _

/- These two exact arithmetic facts use no computation over the 343536 points.
   A=B=6309 suffices for the hyperbola cover, versus 2154506 b rows. -/
example : point 6310 6310 > 10001000000000000000 := by decide +kernel
example : 2154506^3 ≤ (10001000000000000000:ℕ) ∧
    (10001000000000000000:ℕ) < 2154507^3 := by decide +kernel

end Erdos938Finite
