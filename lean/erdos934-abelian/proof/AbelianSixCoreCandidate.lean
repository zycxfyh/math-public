/-
Erdos #934, abelian Cayley degree at most six.
UNCOMPILED proof candidate, 2026-12-28.  No mathematical theorem in
this file is claimed kernel-accepted yet.  Inherits PROOF.md, receipt.json
and verify.mjs in the adjacent existing experiment.
No new graph enumeration is performed by this preparation.
-/
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.Combinatorics.SimpleGraph.Cayley
import Mathlib.Combinatorics.SimpleGraph.LineGraph
import Mathlib.Tactic

namespace Erdos934.AbelianSix

section AlgebraicSemantics

variable {G : Type*} [AddCommGroup G]

/-- The actual radius-two ball, before assuming generator independence. -/
def Ball2 (S : Set G) (x : G) : Prop :=
  x = 0 ∨ x ∈ S ∨ ∃ u ∈ S, ∃ v ∈ S, u + v = x

/-- Logical four-endpoint test for the edges {0,s}, {x,x+t}. -/
def Four (S : Set G) (s t x : G) : Prop :=
  Ball2 S x ∨ Ball2 S (x+t) ∨ Ball2 S (x-s) ∨ Ball2 S (x+t-s)

def Covers (S : Set G) : Prop :=
  ∀ s ∈ S, ∀ t ∈ S, ∀ x, Four S s t x

def Signed (g : Fin 3 → G) : Set G :=
  {s | ∃ i, s = g i ∨ s = -(g i)}

/-- Distinct genuine inverse pairs: excludes identity and involutions. -/
def ValidPairs (g : Fin 3 → G) : Prop :=
  (∀ i, g i ≠ -(g i)) ∧
  ∀ i j, i ≠ j → g i ≠ g j ∧ g i ≠ -(g j)

def Nine (g : Fin 3 → G) : Prop :=
  ∀ i j : Fin 3, ∀ x, Four (Signed g) (g i) (g j) x

/-- Sign changes and permutation are exactly the harmless representation
    quotients. This bridges a normalized witness table to the actual triple,
    not graph-isomorphism guesses or individual-generator unit pruning. -/
theorem signed_perm_sign (g h : Fin 3 → G) (e : Equiv.Perm (Fin 3))
    (he : ∀ i, h i = g (e i) ∨ h i = -(g (e i))) :
    Signed h = Signed g := by
  ext s
  have hh (i : Fin 3) :
      (s = h i ∨ s = -(h i)) ↔
      (s = g (e i) ∨ s = -(g (e i))) := by
    rcases he i with hab | hab
    · rw [hab]
    · rw [hab, neg_neg]
      tauto
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨e i, (hh i).mp hi⟩
  · rintro ⟨j, hj⟩
    obtain ⟨i, rfl⟩ := e.surjective j
    exact ⟨i, (hh i).mpr hj⟩

/-- Orientation selection only. Sorting a triple is another finite
    permutation proof; the two operations must not be conflated. -/
def orientBy (key : G → ℕ) (x : G) : G :=
  if key x < key (-x) then x else -x

theorem orientBy_sign (key : G → ℕ) (x : G) :
    orientBy key x = x ∨ orientBy key x = -x := by
  unfold orientBy
  split <;> simp

theorem orientBy_before (key : G → ℕ) (hinj : Function.Injective key)
    (x : G) (hx : x ≠ -x) :
    key (orientBy key x) < key (-(orientBy key x)) := by
  have hne : key x ≠ key (-x) := fun h => hx (hinj h)
  unfold orientBy
  split
  · assumption
  · rw [neg_neg]
    omega

/-- Exact path-of-length-at-most-two semantics. Adjacency in addCayley
    is the coefficient difference lying in S. -/
theorem ball2_difference (S : Set G) (u v : G) :
    Ball2 S (v-u) ↔
      v = u ∨ v-u ∈ S ∨ ∃ w, w-u ∈ S ∧ v-w ∈ S := by
  constructor
  · rintro (h | h | ⟨a, ha, b, hb, h⟩)
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (Or.inl h)
    · right
      right
      refine ⟨u+a, ?_, ?_⟩
      · have h' : u+a-u = a := by abel
        rw [h']
        exact ha
      · have h' : v-(u+a) = b := by
          calc
            v-(u+a) = (v-u)-a := by abel
            _ = (a+b)-a := by rw [h]
            _ = b := by abel
        rw [h']
        exact hb
  · rintro (rfl | h | ⟨w, hw, hv⟩)
    · exact Or.inl (by simp)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨w-u, hw, v-w, hv, by abel⟩)

/-- Reversing an edge changes its base; no sign type is dropped. -/
theorem four_neg_left (S : Set G) (s t x : G) :
    Four S (-s) t x ↔ Four S s t (x+s) := by
  unfold Four
  rw [show x-(-s) = x+s by abel,
    show x+t-(-s) = x+s+t by abel,
    show x+s-s = x by abel,
    show x+s+t-s = x+t by abel]
  tauto

theorem four_neg_right (S : Set G) (s t x : G) :
    Four S s (-t) x ↔ Four S s t (x-t) := by
  unfold Four
  rw [show x+(-t) = x-t by abel,
    show x-t+t = x by abel]
  tauto

theorem nine_iff_covers (g : Fin 3 → G) :
    Nine g ↔ Covers (Signed g) := by
  constructor
  · intro h s hs t ht x
    obtain ⟨i, rfl | rfl⟩ := hs
    all_goals obtain ⟨j, rfl | rfl⟩ := ht
    · exact h i j x
    · exact (four_neg_right _ _ _ _).mpr (h i j (x-g j))
    · exact (four_neg_left _ _ _ _).mpr (h i j (x+g i))
    · apply (four_neg_left _ _ _ _).mpr
      exact (four_neg_right _ _ _ _).mpr (h i j ((x+g i)-g j))
  · intro h i j x
    exact h (g i) ⟨i, Or.inl rfl⟩ (g j) ⟨j, Or.inl rfl⟩ x

/-- A four-endpoint failure even for one ordered sign pair is a real
    failure of the algebraic condition. The graph-theoretic bridge must
    still be supplied to the upstream SimpleGraph.lineGraph metric. -/
theorem ball2_mem_subgroup {S : Set G} (K : AddSubgroup G)
    (hS : S ⊆ K) {x : G} (hx : Ball2 S x) : x ∈ K := by
  rcases hx with rfl | h | ⟨u, hu, v, hv, rfl⟩
  · exact K.zero_mem
  · exact hS h
  · exact K.add_mem (hS hu) (hS hv)

theorem covers_generates {S : Set G} (h : Covers S)
    (hne : S.Nonempty) : AddSubgroup.closure S = ⊤ := by
  let K := AddSubgroup.closure S
  have hS : S ⊆ K := AddSubgroup.subset_closure
  change K = ⊤
  apply top_unique
  intro x _
  obtain ⟨s, hs⟩ := hne
  have hs' : s ∈ K := hS hs
  rcases h s hs s hs x with h1 | h2 | h3 | h4
  · exact ball2_mem_subgroup K hS h1
  · have hh := K.sub_mem (ball2_mem_subgroup K hS h2) hs'
    simpa using hh
  · have hh := K.add_mem (ball2_mem_subgroup K hS h3) hs'
    simpa using hh
  · have hh := ball2_mem_subgroup K hS h4
    simpa using hh

end AlgebraicSemantics

section FiniteCertificate

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- Native finite sets, no BFS reimplementation. -/
def signedFin (g : Fin 3 → G) : Finset G :=
  Finset.univ.biUnion (fun i => {g i, -(g i)})

theorem signedFin_coe (g : Fin 3 → G) :
    ((signedFin g : Finset G) : Set G) = Signed g := by
  ext x
  simp [signedFin, Signed, eq_comm]

def ballFin (S : Finset G) : Finset G :=
  ({0} ∪ S) ∪ S.biUnion (fun u => S.image (fun v => u+v))

theorem mem_ballFin (S : Finset G) (x : G) :
    x ∈ ballFin S ↔ Ball2 (S : Set G) x := by
  simp only [ballFin, Ball2, Finset.mem_union, Finset.mem_singleton,
    Finset.mem_biUnion, Finset.mem_image, Finset.mem_coe, or_assoc]

def Point (g : Fin 3 → G) (i j : Fin 3) (x : G) : Prop :=
  let B := ballFin (signedFin g)
  x ∈ B ∨ x+g j ∈ B ∨ x-g i ∈ B ∨ x+g j-g i ∈ B

instance pointDecidable (g : Fin 3 → G) (i j : Fin 3) (x : G) :
    Decidable (Point g i j x) := by
  unfold Point
  infer_instance

theorem point_iff_four (g : Fin 3 → G) (i j : Fin 3) (x : G) :
    Point g i j x ↔ Four (Signed g) (g i) (g j) x := by
  simp [Point, Four, mem_ballFin, signedFin_coe]

/-- A certificate is only two source directions and a missing target.
    It remains checked by mathlib finite set operations at the kernel. -/
structure RejectWitness (G : Type*) where
  i : Fin 3
  j : Fin 3
  x : G

def checkReject (g : Fin 3 → G) (w : RejectWitness G) : Bool :=
  !(decide (Point g w.i w.j w.x))

theorem reject_sound (g : Fin 3 → G) (w : RejectWitness G)
    (hw : checkReject g w = true) : ¬ Covers (Signed g) := by
  intro h
  have hfour := (nine_iff_covers g).mpr h w.i w.j w.x
  have hp := (point_iff_four g w.i w.j w.x).mpr hfour
  simp [checkReject, hp] at hw

/-- A table of witnesses is not assumed complete; its coverage is an
    explicit premise to be discharged separately by finite enumeration
    of normalized representatives. No external solver trust is needed. -/
theorem reject_covered_domain (domain : Set (Fin 3 → G))
    (certificate : ∀ g ∈ domain, ∃ w, checkReject g w = true) :
    ∀ g ∈ domain, ¬ Covers (Signed g) := by
  intro g hg
  obtain ⟨w, hw⟩ := certificate g hg
  exact reject_sound g w hw

end FiniteCertificate

section RankFour

/-- Only needed rank obstruction; avoids general minimum-generator theorem.
    Elementary divisor case C2^4 × C3 has this surjective projection. -/
abbrev Bits (n : ℕ) := Fin n → ZMod 2
abbrev CriticalRankFour := Bits 4 × ZMod 3
abbrev ThreeCyclic (u v w : ℕ) := ZMod u × ZMod v × ZMod w

def evalBits (v : Fin 3 → Bits 4) : Bits 3 →+ Bits 4 where
  toFun b j := ∑ i, b i * v i j
  map_zero' := by ext j; simp
  map_add' b c := by
    ext j
    simp [add_mul, Finset.sum_add_distrib]

theorem evalBits_basis (v : Fin 3 → Bits 4) (i : Fin 3) :
    v i ∈ (evalBits v).range := by
  refine ⟨fun k => if k=i then 1 else 0, ?_⟩
  ext j
  simp [evalBits, ite_mul]

theorem no_three_generators_of_rank_four {G : Type*} [AddCommGroup G]
    (π : G →+ Bits 4) (hsurj : Function.Surjective π)
    (g : Fin 3 → G) :
    AddSubgroup.closure (Signed g) ≠ ⊤ := by
  intro hgen
  let f := evalBits (fun i => π (g i))
  have hS : Signed g ⊆ AddSubgroup.comap π f.range := by
    rintro s ⟨i, rfl | rfl⟩
    · change π (g i) ∈ f.range
      exact evalBits_basis _ i
    · change π (-(g i)) ∈ f.range
      rw [map_neg]
      exact f.range.neg_mem (evalBits_basis _ i)
  have hfull := (AddSubgroup.closure_le _).mpr hS
  rw [hgen] at hfull
  have hsurjf : Function.Surjective f := by
    intro y
    obtain ⟨x, rfl⟩ := hsurj y
    have hx := hfull (show x ∈ (⊤ : AddSubgroup G) by simp)
    change π x ∈ f.range at hx
    exact hx
  have hcard := Fintype.card_le_of_surjective f hsurjf
  norm_num [Bits, Fintype.card_fun, ZMod.card] at hcard

theorem rank_four_cannot_cover (g : Fin 3 → CriticalRankFour) :
    ¬ Covers (Signed g) := by
  intro h
  let π : CriticalRankFour →+ Bits 4 :=
    { toFun := Prod.fst, map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hsurj : Function.Surjective π := fun y => ⟨(y, 0), rfl⟩
  have hne : (Signed g).Nonempty := ⟨g 0, 0, Or.inl rfl⟩
  exact no_three_generators_of_rank_four π hsurj g (covers_generates h hne)

end RankFour

section OrderDomain

/-- Complete prime-power list between 2 and 51; includes powers that
    may not actually divide a critical group order. -/
def primePowers : List ℕ :=
  [2,3,4,5,7,8,9,11,13,16,17,19,23,25,27,29,31,32,37,41,43,47,49]

private theorem pp_ge_two {d : ℕ} (hd : d ∈ primePowers) : 2 ≤ d := by
  simp [primePowers] at hd
  omega

/-- This tiny bounded classification is separate from graph enumeration. -/
private theorem finite_prime_power_domain :
    ∀ (p : Fin 52) (k : Fin 6),
      Nat.Prime p.val → 0 < k.val → p.val ^ k.val ≤ 51 →
        p.val ^ k.val ∈ primePowers := by
  decide

theorem prime_power_mem {p k : ℕ} (hp : p.Prime) (hk : 0 < k)
    (hm : p^k ≤ 51) : p^k ∈ primePowers := by
  have hp2 := hp.two_le
  have hpk : p ≤ p^k := by
    have hh : p^1 ≤ p^k := Nat.pow_le_pow_right (by omega) (by omega)
    simpa using hh
  have hk6 : k < 6 := by
    by_contra! h
    have h1 : (2:ℕ)^6 ≤ 2^k := Nat.pow_le_pow_right (by decide) h
    have h2 : (2:ℕ)^k ≤ p^k := Nat.pow_le_pow_left hp2 k
    norm_num at h1
    omega
  exact finite_prime_power_domain ⟨p, by omega⟩ ⟨k, hk6⟩ hp hk hm

theorem two_pow_le_prod (xs : List ℕ) (h : ∀ x ∈ xs, 2 ≤ x) :
    2^xs.length ≤ xs.prod := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.length_cons, List.prod_cons, pow_succ']
    exact Nat.mul_le_mul (h a (by simp)) (ih (fun x hx => h x (by simp [hx])))

theorem dvd_prod_of_mem {d : ℕ} {xs : List ℕ} (hd : d ∈ xs) :
    d ∣ xs.prod := by
  induction xs with
  | nil => simp at hd
  | cons a xs ih =>
    rcases List.mem_cons.mp hd with rfl | h
    · exact ⟨xs.prod, rfl⟩
    · obtain ⟨k, hk⟩ := ih h
      refine ⟨a*k, ?_⟩
      simp only [List.prod_cons, hk]
      ac_rfl

/-- Generate only sorted elementary-divisor lists. Recursion fuel is
    bounded by log_2(51) = 5, not by group vertices. -/
def factors : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, n, _ => if n=1 then [[]] else []
  | fuel+1, n, lo =>
      if n=1 then [[]] else
        (primePowers.filter (fun d => decide (lo ≤ d ∧ d ∣ n))).flatMap
          (fun d => (factors fuel (n/d) d).map (fun ds => d::ds))

theorem factors_complete {xs : List ℕ} {fuel n lo : ℕ}
    (hlen : xs.length ≤ fuel) (hprod : xs.prod = n)
    (hsorted : xs.Pairwise (· ≤ ·))
    (hlo : ∀ x ∈ xs, lo ≤ x)
    (hmem : ∀ x ∈ xs, x ∈ primePowers) :
    xs ∈ factors fuel n lo := by
  induction xs generalizing fuel n lo with
  | nil =>
    have hn : n=1 := by simpa using hprod.symm
    subst n
    cases fuel <;> simp [factors]
  | cons d ds ih =>
    cases fuel with
    | zero => simp at hlen
    | succ fuel =>
      have hd := hmem d (by simp)
      have hd2 := pp_ge_two hd
      have hds : ∀ x ∈ ds, x ∈ primePowers := fun x hx => hmem x (by simp [hx])
      have hpos : 0 < ds.prod := by
        have h1 := two_pow_le_prod ds (fun x hx => pp_ge_two (hds x hx))
        have h2 : 0 < (2:ℕ)^ds.length := pow_pos (by decide) _
        omega
      have hn : n ≠ 1 := by
        have hmul := Nat.mul_le_mul hd2 (show 1 ≤ ds.prod by omega)
        simp only [List.prod_cons] at hprod
        omega
      have hdvd : d ∣ n := ⟨ds.prod, by simpa using hprod.symm⟩
      have hdiv : n/d = ds.prod := by
        rw [←hprod, List.prod_cons]
        exact Nat.mul_div_cancel_left _ (by omega)
      have hsorted' := List.pairwise_cons.mp hsorted
      have hrec : ds ∈ factors fuel (n/d) d :=
        ih (by simpa using hlen) hdiv.symm hsorted'.2 hsorted'.1 hds
      simp only [factors, if_neg hn, List.mem_flatMap]
      refine ⟨d, ?_, ?_⟩
      · simp only [List.mem_filter, decide_eq_true_eq]
        exact ⟨hd, hlo d (by simp), hdvd⟩
      · exact List.mem_map.mpr ⟨ds, hrec, rfl⟩

/-- All 24 sorted prime-power elementary-divisor shapes in orders 38..51.
    Fourteen cyclic; nine noncyclic of rank <=3; one rank-four obstruction. -/
def criticalCatalog : List (List ℕ) :=
 [
  [2,19], [3,13],
  [5,8], [2,4,5], [2,2,2,5],
  [41], [2,3,7], [43], [4,11], [2,2,11],
  [5,9], [3,3,5], [2,23], [47],
  [3,16], [2,3,8], [3,4,4], [2,2,3,4], [2,2,2,2,3],
  [49], [7,7], [2,25], [2,5,5], [3,17]
 ]

/-- Tiny concrete computation to close the mathematical factor-list
    coverage. This is NOT enumeration of Cayley graphs or proof search.
    The candidate will be checked with Lean kernel reduction only. -/
theorem critical_catalog_exact :
    ((List.range 14).flatMap (fun i => factors 5 (38+i) 2)).toFinset =
      criticalCatalog.toFinset := by
  decide

theorem critical_catalog_complete {xs : List ℕ}
    (hsorted : xs.Pairwise (· ≤ ·))
    (hpow : ∀ x ∈ xs, ∃ p k : ℕ, p.Prime ∧ 0<k ∧ x=p^k)
    (hlow : 38 ≤ xs.prod) (hhigh : xs.prod ≤ 51) :
    xs ∈ criticalCatalog := by
  have hxpp : ∀ x ∈ xs, x ∈ primePowers := by
    intro x hx
    obtain ⟨p, k, hp, hk, rfl⟩ := hpow x hx
    have hle := Nat.le_of_dvd (by omega : 0 < xs.prod) (dvd_prod_of_mem hx)
    exact prime_power_mem hp hk (by omega)
  have h2 : ∀ x ∈ xs, 2 ≤ x := fun x hx => pp_ge_two (hxpp x hx)
  have hlen : xs.length ≤ 5 := by
    by_contra! hh
    have ha : (2:ℕ)^6 ≤ 2^xs.length := Nat.pow_le_pow_right (by decide) (by omega)
    have hb := two_pow_le_prod xs h2
    norm_num at ha
    omega
  let i := xs.prod - 38
  have hi : i < 14 := by dsimp [i]; omega
  have hni : xs.prod = 38+i := by dsimp [i]; omega
  have hrow := factors_complete hlen hni hsorted h2 hxpp
  have hall : xs ∈ ((List.range 14).flatMap
      (fun i => factors 5 (38+i) 2)).toFinset := by
    apply List.mem_toFinset.mpr
    exact List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, hrow⟩
  rw [critical_catalog_exact] at hall
  exact List.mem_toFinset.mp hall

/-- CRT-normalized representation of the nine noncyclic cases inherited
    from the checked source. The type correspondence to elementary direct
    sums must be constructed with actual upstream CRT equivalences. -/
def criticalNonCyclic : List (ℕ × ℕ × ℕ) :=
  [(1,2,20),(1,2,22),(1,2,24),(1,3,15),(1,4,12),
   (1,5,10),(1,7,7),(2,2,10),(2,2,12)]

/-
Remaining composition obligations (not assumptions or axioms here):
1. Extract elementary prime-power factors from
   AddCommGroup.equiv_directSum_zmod_of_finite, cardinal product via
   DirectSum.addEquivProd. Sort them, apply critical_catalog_complete.
2. Use ZMod.chineseRemainder on coprime factors and explicit product
   permutation to obtain cyclic / criticalNonCyclic / CriticalRankFour.
   Example [2,2,2,2,3] maps to (Fin 4 → ZMod 2) × ZMod 3.
3. For genuine inverse pairs use lexicographic coordinate representatives;
   signed_perm_sign and orientBy_before handle the semantic quotient;
   prove injective mixed-radix key and sorting a triple of distinct pairs.
   Current checkReject is sound with or without this normalization; a
   complete witness-table theorem must supply actual coverage explicitly.
4. Prove native SimpleGraph.addCayley/lineGraph metric -> Covers, including
   coincident edges and length-zero endpoint paths. Use ball2_difference.
5. Prove cardinal upper bounds from finite lift (51; 36/34/32; degree5
   26/24/22; existing degree<=4 result); connect the exact graph witnesses
   and two cyclic isomorphism classes. Do not infer the full theorem
   from the finite catalog or individual reject_sound alone.
-/

end OrderDomain

#print axioms signed_perm_sign
#print axioms orientBy_before
#print axioms nine_iff_covers
#print axioms reject_sound
#print axioms rank_four_cannot_cover
#print axioms critical_catalog_complete

end Erdos934.AbelianSix
