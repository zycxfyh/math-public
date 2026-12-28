/-
Erdos #934 -- sorted factor transport and finite critical-group classification.
UNCOMPILED candidate; exact native declarations checked against Mathlib
56a005855ea17e0b0958f73ec801ae140b0a1679 and Lean 4.35.0 source.
No new graph enumeration; no solver or native oracle.
This is the algebra classification bridge, not the full extremum theorem.
-/
import AbelianSixNativeBridgeCandidate
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.Sort

namespace Erdos934.AbelianSix

/-- A literal ordered list of cyclic direct factors.  The empty
    product is the trivial *existing* additive group ZMod 1.
    This representation is only the induction interface to List.Perm,
    not another group classification or a runtime abstraction. -/
def FactorProd : List ℕ → Type
  | [] => ZMod 1
  | a :: xs => ZMod a × FactorProd xs

instance factorProdAddCommGroup (xs : List ℕ) : AddCommGroup (FactorProd xs) := by
  induction xs with
  | nil => exact inferInstanceAs (AddCommGroup (ZMod 1))
  | cons a xs ih =>
    letI : AddCommGroup (FactorProd xs) := ih
    exact inferInstanceAs (AddCommGroup (ZMod a × FactorProd xs))

/-- Reorder the first two factors using the native associativity and
    commutativity of additive products, without identifying moduli. -/
private def factorSwap (a b : ℕ) (xs : List ℕ) :
    FactorProd (a::b::xs) ≃+ FactorProd (b::a::xs) := by
  change ZMod a × (ZMod b × FactorProd xs) ≃+
    ZMod b × (ZMod a × FactorProd xs)
  let ab : ZMod a × ZMod b ≃+ ZMod b × ZMod a := AddEquiv.prodComm
  let l : ZMod a × (ZMod b × FactorProd xs) ≃+
      (ZMod a × ZMod b) × FactorProd xs := AddEquiv.prodAssoc.symm
  exact (l.trans (ab.prodCongr (AddEquiv.refl _))).trans AddEquiv.prodAssoc

/-- List.Perm lives in Prop.  The result is Nonempty (also Prop), so
    this induction does not eliminate a proof into computational Type. -/
theorem factorProd_perm {xs ys : List ℕ} (h : xs.Perm ys) :
    Nonempty (FactorProd xs ≃+ FactorProd ys) := by
  induction h with
  | nil => exact ⟨AddEquiv.refl _⟩
  | cons a _ ih =>
    obtain ⟨e⟩ := ih
    exact ⟨(AddEquiv.refl (ZMod a)).prodCongr e⟩
  | swap a b xs => exact ⟨factorSwap b a xs⟩
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨e₁⟩ := ih₁
    obtain ⟨e₂⟩ := ih₂
    exact ⟨e₁.trans e₂⟩

/-- The exact dependent Pi of the given moduli, not just a cardinality
    match, is equivalent to the ordered list product. -/
noncomputable def indexedFactors (n : ℕ) (f : Fin n → ℕ) :
    (∀ i : Fin n, ZMod (f i)) ≃+ FactorProd (List.ofFn f) := by
  induction n with
  | zero =>
    rw [List.ofFn_zero]
    change (∀ i : Fin 0, ZMod (f i)) ≃+ ZMod 1
    exact
      { toFun := fun _ => 0
        invFun := fun _ i => Fin.elim0 i
        left_inv := by intro x; funext i; exact Fin.elim0 i
        right_inv := fun _ => Subsingleton.elim _ _
        map_add' := by intros; simp }
  | succ n ih =>
    rw [List.ofFn_succ]
    let split : (∀ i : Fin (n+1), ZMod (f i)) ≃+
          ZMod (f 0) × (∀ i : Fin n, ZMod (f i.succ)) :=
      { (Fin.consEquiv (fun i => ZMod (f i))).symm with
        map_add' := fun _ _ => rfl }
    exact split.trans ((AddEquiv.refl _).prodCongr (ih (fun i => f i.succ)))

/-- The list-product version of additive product associativity. -/
def FactorProd.appendEquiv (xs ys : List ℕ) :
    FactorProd (xs ++ ys) ≃+ (FactorProd xs × FactorProd ys) := by
  induction xs with
  | nil =>
    change FactorProd ys ≃+ ZMod 1 × FactorProd ys
    exact AddEquiv.uniqueProd.symm
  | cons a xs ih =>
    exact ((AddEquiv.refl (ZMod a)).prodCongr ih).trans AddEquiv.prodAssoc.symm

/-- Extract the actual typed product from the upstream structure theorem,
    reindex its dependent functions by the native finite equivalence,
    then transport that product across the exact sorting permutation.
    This closes the factor-list/domain completeness bridge. -/
theorem native_sorted_product
    (G : Type*) [AddCommGroup G] [Fintype G]
    : ∃ xs : List ℕ, xs.Pairwise (· ≤ ·) ∧
      (∀ x ∈ xs, ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ x=q^j) ∧
      xs.prod = Fintype.card G ∧ Nonempty (G ≃+ FactorProd xs) := by
  classical
  obtain ⟨ι, inst, p, k, hp, ⟨e⟩⟩ := native_prime_power_product G
  letI : Fintype ι := inst
  let m := Fintype.card ι
  let b : ι ≃ Fin m := Fintype.equivFin ι
  let a : Fin m → ℕ := fun i => (p (b.symm i)) ^ (k (b.symm i))
  letI (i : Fin m) : NeZero (a i) := ⟨pow_ne_zero _ (hp (b.symm i)).1.ne_zero⟩
  let reindex : (∀ i : ι, ZMod (p i ^ k i)) ≃+
      (∀ i : Fin m, ZMod (a i)) :=
    { Equiv.piCongrLeft' (fun i => ZMod (p i ^ k i)) b with
      map_add' := fun _ _ => rfl }
  let raw := List.ofFn a
  have hraw : raw.prod = Fintype.card G := by
    dsimp [raw]
    rw [List.prod_ofFn]
    have hh := Fintype.card_congr (e.trans reindex).toEquiv
    simpa using hh.symm
  have hprime : ∀ x ∈ raw, ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ x = q^j := by
    dsimp [raw]
    apply (List.forall_mem_ofFn_iff (f := a) (P := fun x => ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ x = q^j)).mpr
    intro i
    exact ⟨p (b.symm i), k (b.symm i), (hp (b.symm i)).1,
      (hp (b.symm i)).2, rfl⟩
  let xs := List.mergeSort raw (· ≤ ·)
  have hperm : xs.Perm raw := List.mergeSort_perm _ _
  have hsort : xs.Pairwise (· ≤ ·) := List.pairwise_mergeSort' _ _
  have hprod : xs.prod = Fintype.card G := hperm.prod_eq.trans hraw
  have hpp : ∀ x ∈ xs, ∃ q j : ℕ, q.Prime ∧ 0 < j ∧ x=q^j :=
    fun x hx => hprime x (hperm.mem_iff.mp hx)
  obtain ⟨sorted⟩ := factorProd_perm hperm.symm
  exact ⟨xs,hsort,hpp,hprod,⟨((e.trans reindex).trans (indexedFactors m a)).trans sorted⟩⟩

theorem critical_group_sorted_product (G : Type*) [AddCommGroup G] [Fintype G]
    (hlow : 38 ≤ Fintype.card G) (hhigh : Fintype.card G ≤ 51) :
    ∃ xs ∈ criticalCatalog, xs.prod = Fintype.card G ∧
      Nonempty (G ≃+ FactorProd xs) := by
  obtain ⟨xs,hs,hp,hc,he⟩ := native_sorted_product G
  exact ⟨xs, critical_catalog_complete hs hp (by simpa [hc] using hlow)
    (by simpa [hc] using hhigh),hc,he⟩

section FiniteCRT

/-- Exact native Chinese remainder theorem; the input proof is required,
    hence equal/noncoprime modulus factors are never silently merged. -/
private def zipCRT (a b : ℕ) (hc : a.Coprime b) :
    ZMod a × ZMod b ≃+ ZMod (a*b) :=
  (ZMod.chineseRemainder hc).toAddEquiv.symm

private def single (a : ℕ) : FactorProd [a] ≃+ ZMod a := by
  change ZMod a × ZMod 1 ≃+ ZMod a
  exact AddEquiv.prodUnique

private def pair (a b : ℕ) : FactorProd [a,b] ≃+ ZMod a × ZMod b :=
  (AddEquiv.refl _).prodCongr (single b)

private def pairCRT (a b : ℕ) (h : a.Coprime b) :
    FactorProd [a,b] ≃+ ZMod (a*b) :=
  (pair a b).trans (zipCRT a b h)

private def tripleTailCRT (a b c : ℕ) (h : b.Coprime c) :
    FactorProd [a,b,c] ≃+ ZMod a × ZMod (b*c) :=
  (AddEquiv.refl _).prodCongr (pairCRT b c h)

private def tripleCRT (a b c : ℕ) (hbc : b.Coprime c) (ha : a.Coprime (b*c)) :
    FactorProd [a,b,c] ≃+ ZMod (a*(b*c)) :=
  (tripleTailCRT a b c hbc).trans (zipCRT a (b*c) ha)

private def quadrupleTailCRT (a b c d : ℕ) (h : c.Coprime d) :
    FactorProd [a,b,c,d] ≃+ (ZMod a × ZMod b × ZMod (c*d)) :=
  (AddEquiv.refl _).prodCongr (tripleTailCRT b c d h)

private def addTrivial (a b : ℕ) :
    (ZMod a × ZMod b) ≃+ ThreeCyclic 1 a b :=
  AddEquiv.uniqueProd.symm

/-- The exceptional group is C2^4 × C3, not a three-factor group.
    Factor reindexing explicitly retains all four binary components. -/
private noncomputable def criticalRankFourEquiv :
    FactorProd [2,2,2,2,3] ≃+ CriticalRankFour := by
  have e₄ : FactorProd [2,2,2,2] ≃+ Bits 4 := by
    exact (indexedFactors 4 (fun _ => 2)).symm
  exact (FactorProd.appendEquiv [2,2,2,2] [3]).trans
    (e₄.prodCongr (single 3))

/-- Concrete native CRT witnesses for every one of the 24 critical
    shapes.  The coproduct class is either cyclic of the actual list
    product, one of the nine specific noncyclic groups, or the rank-four
    group.  All coprimeness obligations are tiny kernel `decide` proofs. -/
theorem classify_critical_factors (xs : List ℕ) (h : xs ∈ criticalCatalog) :
    Nonempty (FactorProd xs ≃+ ZMod xs.prod) ∨
      (∃ u v w : ℕ, (u,v,w) ∈ criticalNonCyclic ∧
        Nonempty (FactorProd xs ≃+ ThreeCyclic u v w)) ∨
      Nonempty (FactorProd xs ≃+ CriticalRankFour) := by
  simp only [criticalCatalog, List.mem_cons, List.mem_nil_iff, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl ⟨pairCRT 2 19 (by decide)⟩
  · exact Or.inl ⟨pairCRT 3 13 (by decide)⟩
  · exact Or.inl ⟨pairCRT 5 8 (by decide)⟩
  · exact Or.inr (Or.inl ⟨1,2,20,by decide,
      ⟨(tripleTailCRT 2 4 5 (by decide)).trans (addTrivial 2 20)⟩⟩)
  · exact Or.inr (Or.inl ⟨2,2,10,by decide,
      ⟨quadrupleTailCRT 2 2 2 5 (by decide)⟩⟩)
  · exact Or.inl ⟨single 41⟩
  · exact Or.inl ⟨tripleCRT 2 3 7 (by decide) (by decide)⟩
  · exact Or.inl ⟨single 43⟩
  · exact Or.inl ⟨pairCRT 4 11 (by decide)⟩
  · exact Or.inr (Or.inl ⟨1,2,22,by decide,
      ⟨(tripleTailCRT 2 2 11 (by decide)).trans (addTrivial 2 22)⟩⟩)
  · exact Or.inl ⟨pairCRT 5 9 (by decide)⟩
  · exact Or.inr (Or.inl ⟨1,3,15,by decide,
      ⟨(tripleTailCRT 3 3 5 (by decide)).trans (addTrivial 3 15)⟩⟩)
  · exact Or.inl ⟨pairCRT 2 23 (by decide)⟩
  · exact Or.inl ⟨single 47⟩
  · exact Or.inl ⟨pairCRT 3 16 (by decide)⟩
  · exact Or.inr (Or.inl ⟨1,2,24,by decide,
      ⟨(tripleTailCRT 2 3 8 (by decide)).trans (addTrivial 2 24)⟩⟩)
  · exact Or.inr (Or.inl ⟨1,4,12,by decide,
      ⟨((factorSwap 3 4 [4]).trans (tripleTailCRT 4 3 4 (by decide))).trans
          (addTrivial 4 12)⟩⟩)
  · exact Or.inr (Or.inl ⟨2,2,12,by decide,
      ⟨quadrupleTailCRT 2 2 3 4 (by decide)⟩⟩)
  · exact Or.inr (Or.inr ⟨criticalRankFourEquiv⟩)
  · exact Or.inl ⟨single 49⟩
  · exact Or.inr (Or.inl ⟨1,7,7,by decide,⟨(pair 7 7).trans (addTrivial 7 7)⟩⟩)
  · exact Or.inl ⟨pairCRT 2 25 (by decide)⟩
  · exact Or.inr (Or.inl ⟨1,5,10,by decide,
      ⟨((factorSwap 2 5 [5]).trans (tripleTailCRT 5 2 5 (by decide))).trans
          (addTrivial 5 10)⟩⟩)
  · exact Or.inl ⟨pairCRT 3 17 (by decide)⟩

/-- Every finite abelian group of critical order is classified by the
    original upstream theorem, actual sorting permutation, and its
    24 concrete CRT branches.  No generator assumption is made here. -/
theorem critical_native_groups
    (G : Type*) [AddCommGroup G] [Fintype G]
    (hlow : 38 ≤ Fintype.card G) (hhigh : Fintype.card G ≤ 51) :
    Nonempty (G ≃+ ZMod (Fintype.card G)) ∨
      (∃ u v w : ℕ, (u,v,w) ∈ criticalNonCyclic ∧
        Nonempty (G ≃+ ThreeCyclic u v w)) ∨
      Nonempty (G ≃+ CriticalRankFour) := by
  obtain ⟨xs,hxs,hcard,⟨e⟩⟩ := critical_group_sorted_product G hlow hhigh
  rcases classify_critical_factors xs hxs with hf | ⟨u,v,w,hm,⟨f⟩⟩ | hf
  · obtain ⟨f⟩ := hf
    exact Or.inl ⟨hcard ▸ e.trans f⟩
  · exact Or.inr (Or.inl ⟨u,v,w,hm,⟨e.trans f⟩⟩)
  · obtain ⟨f⟩ := hf
    exact Or.inr (Or.inr ⟨e.trans f⟩)

/-- For the actual three inverse pairs, rank-four is excluded using the
    previously proposed native generator obstruction and Covers transport. -/
theorem critical_group_covering_cases
    (G : Type*) [AddCommGroup G] [Fintype G]
    (hlow : 38 ≤ Fintype.card G) (hhigh : Fintype.card G ≤ 51)
    (g : Fin 3 → G) (hc : Covers (Signed g)) :
    Nonempty (G ≃+ ZMod (Fintype.card G)) ∨
      (∃ u v w : ℕ, (u,v,w) ∈ criticalNonCyclic ∧
        Nonempty (G ≃+ ThreeCyclic u v w)) := by
  rcases critical_native_groups G hlow hhigh with he | ⟨u,v,w,h,⟨e⟩⟩ | he
  · exact Or.inl he
  · exact Or.inr ⟨u,v,w,h,⟨e⟩⟩
  · obtain ⟨e⟩ := he
    exact False.elim (rank_four_cannot_cover (e ∘ g)
      ((signed_covers_transport e g).mpr hc))

/-- The degree-four critical orders 21,22,23 are exactly the three
    prime-power shapes below. The same native sorted product and bounded
    factor-list completeness theorem are reused. -/
def smallCriticalCatalog : List (List ℕ) := [[3,7],[2,11],[23]]

theorem small_catalog_exact :
    ((List.range 3).flatMap (fun i => factors 5 (21+i) 2)).toFinset =
      smallCriticalCatalog.toFinset := by decide

theorem small_catalog_complete {xs : List ℕ} (hs : xs.Pairwise (· ≤ ·))
    (hp : ∀ x ∈ xs, ∃ q j : ℕ, q.Prime ∧ 0<j ∧ x=q^j)
    (hlo : 21≤xs.prod) (hhi : xs.prod≤23) : xs∈smallCriticalCatalog := by
  have hpp : ∀ x∈xs, x∈primePowers := by
    intro x hx
    obtain ⟨q,k,hq,hk,rfl⟩ := hp x hx
    have hle := Nat.le_of_dvd (by omega : 0<xs.prod) (dvd_prod_of_mem hx)
    exact prime_power_mem hq hk (by omega)
  have h₂ : ∀ x∈xs, 2≤x := by
    intro x hx
    have h := hpp x hx
    simp [primePowers] at h
    omega
  have hlen : xs.length≤5 := by
    by_contra! hn
    have hA : (2:ℕ)^6 ≤ 2^xs.length := Nat.pow_le_pow_right (by decide) (by omega)
    have hB := two_pow_le_prod xs h₂
    norm_num at hA
    omega
  let i := xs.prod-21
  have hi : i<3 := by dsimp [i]; omega
  have hni : xs.prod=21+i := by dsimp [i]; omega
  have hf := factors_complete hlen hni hs h₂ hpp
  have hset : xs∈((List.range 3).flatMap (fun i => factors 5 (21+i) 2)).toFinset :=
    List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hi,hf⟩)
  rw [small_catalog_exact] at hset
  exact List.mem_toFinset.mp hset

theorem small_critical_cyclic (G : Type*) [AddCommGroup G] [Fintype G]
    (hlo : 21≤Fintype.card G) (hhi : Fintype.card G≤23) :
    Nonempty (G ≃+ ZMod (Fintype.card G)) := by
  obtain ⟨xs,hs,hp,hprod,⟨e⟩⟩ := native_sorted_product G
  have hx := small_catalog_complete hs hp (by simpa [hprod] using hlo) (by simpa [hprod] using hhi)
  simp only [smallCriticalCatalog,List.mem_cons,List.mem_nil_iff,or_false] at hx
  have hcyc : Nonempty (FactorProd xs ≃+ ZMod xs.prod) := by
    rcases hx with rfl|rfl|rfl
    · exact ⟨pairCRT 3 7 (by decide)⟩
    · exact ⟨pairCRT 2 11 (by decide)⟩
    · exact ⟨single 23⟩
  obtain ⟨f⟩ := hcyc
  exact ⟨hprod ▸ e.trans f⟩

end FiniteCRT

#print axioms factorProd_perm
#print axioms critical_group_sorted_product
#print axioms classify_critical_factors
#print axioms critical_native_groups
#print axioms critical_group_covering_cases
end Erdos934.AbelianSix
