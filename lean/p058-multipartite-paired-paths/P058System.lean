import P058Counts
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Find
import Mathlib.Logic.Function.Basic

namespace P058
open SimpleGraph
open scoped BigOperators

variable {V C I : Type*} [Fintype V] [Fintype I]
    [DecidableEq V] [DecidableEq C] [DecidableEq I]
variable (c : V → C) (s t : I → V)

/-- Pair-indexed actual native simple paths with pairwise disjoint supports. -/
structure Partial where
  walk : ∀ i : I, (multipartite c).Walk (s i) (t i)
  path : ∀ i, (walk i).IsPath
  sep : ∀ i j, i ≠ j → ∀ v, v ∈ (walk i).support → v ∉ (walk j).support

def used (P : Partial c s t) : Finset V :=
  Finset.univ.biUnion (fun i => supportSet c (P.walk i))

theorem mem_used (P : Partial c s t) (v : V) :
    v ∈ used c s t P ↔ ∃ i, v ∈ (P.walk i).support := by
  simp [used, supportSet]

theorem support_disjoint (P : Partial c s t) {i j : I} (h : i ≠ j) :
    Disjoint (supportSet c (P.walk i)) (supportSet c (P.walk j)) := by
  apply Finset.disjoint_left.mpr
  intro v hi hj
  exact P.sep i j h v (by simpa [supportSet] using hi)
    (by simpa [supportSet] using hj)

theorem used_card (P : Partial c s t) :
    (used c s t P).card = ∑ i, (supportSet c (P.walk i)).card := by
  apply Finset.card_biUnion
  intro i hi j hj hij
  exact support_disjoint c s t P hij

theorem color_used_card (P : Partial c s t) (k : C) :
    colorCard c k (used c s t P) = ∑ i, colorCard c k (supportSet c (P.walk i)) := by
  have he : (used c s t P).filter (fun v => c v = k) =
      Finset.univ.biUnion (fun i => (supportSet c (P.walk i)).filter (fun v => c v = k)) := by
    ext v
    simp only [used, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨i, hi⟩, hv⟩
      exact ⟨i, hi, hv⟩
    · rintro ⟨i, hi, hv⟩
      exact ⟨⟨i, hi⟩, hv⟩
  unfold colorCard
  rw [he]
  apply Finset.card_biUnion
  intro i hi j hj hij
  apply Finset.disjoint_left.mpr
  intro v vi vj
  exact Finset.disjoint_left.mp (support_disjoint c s t P hij)
    (Finset.mem_filter.mp vi).1 (Finset.mem_filter.mp vj).1

def endpointCount (k : C) : ℕ :=
  ∑ i, (indicator c k (s i) + indicator c k (t i))

theorem partial_incidence (P : Partial c s t) (k : C) :
    2 * colorCard c k (used c s t P) + Fintype.card I ≤
      (used c s t P).card + endpointCount c s t k := by
  have h := Finset.sum_le_sum
    (s := (Finset.univ : Finset I))
    (fun i _ => incidence_le c (P.walk i) (P.path i) k)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, smul_eq_mul, mul_one] at h
  rw [used_card, color_used_card]
  simpa [endpointCount, Finset.sum_add_distrib, add_assoc] using h

theorem partial_touch_eq (P : Partial c s t) (k : C)
    (h : ∀ i, Touch c k (P.walk i)) :
    2 * colorCard c k (used c s t P) + Fintype.card I =
      (used c s t P).card + endpointCount c s t k := by
  have hh : (∑ i, (2 * colorCard c k (supportSet c (P.walk i)) + 1)) =
      ∑ i, ((supportSet c (P.walk i)).card + indicator c k (s i) + indicator c k (t i)) :=
    Finset.sum_congr rfl (fun i _ => incidence_touch c (P.walk i) (P.path i) k (h i))
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, smul_eq_mul, mul_one] at hh
  rw [used_card, color_used_card]
  simpa [endpointCount, Finset.sum_add_distrib, add_assoc] using hh

/-- Replace one path, adding a fresh finite set without changing any endpoints. -/
theorem replace_path (P : Partial c s t) (j : I)
    (extra : Finset V) (hdisj : Disjoint extra (used c s t P))
    (q : (multipartite c).Walk (s j) (t j)) (hq : q.IsPath)
    (hmem : ∀ v, v ∈ q.support ↔ v ∈ extra ∨ v ∈ (P.walk j).support) :
    ∃ Q : Partial c s t, used c s t Q = extra ∪ used c s t P := by
  classical
  let f := Function.update P.walk j q
  have hj : f j = q := by simp [f]
  have hne : ∀ i, i ≠ j → f i = P.walk i := by
    intro i hi
    simp [f, hi]
  have hp : ∀ i, (f i).IsPath := by
    intro i
    by_cases h : i = j
    · subst i
      simpa [hj] using hq
    · simpa [hne i h] using P.path i
  have hfresh : ∀ v ∈ extra, ∀ i, v ∉ (P.walk i).support := by
    intro v hv i hi
    exact (Finset.disjoint_left.mp hdisj hv) ((mem_used c s t P v).mpr ⟨i, hi⟩)
  let Q : Partial c s t :=
    { walk := f
      path := hp
      sep := by
        intro i k hik v hv hk
        by_cases hi : i = j
        · subst i
          have hkj : k ≠ j := Ne.symm hik
          rw [hj] at hv
          rw [hne k hkj] at hk
          rcases (hmem v).mp hv with he | he
          · exact hfresh v he k hk
          · exact P.sep j k hik v he hk
        · rw [hne i hi] at hv
          by_cases hk' : k = j
          · subst k
            rw [hj] at hk
            rcases (hmem v).mp hk with he | he
            · exact hfresh v he i hv
            · exact P.sep i j hik v hv he
          · rw [hne k hk'] at hk
            exact P.sep i k hik v hv hk }
  refine ⟨Q, ?_⟩
  ext v
  simp only [mem_used, Finset.mem_union]
  constructor
  · rintro ⟨i, hi⟩
    change v ∈ (f i).support at hi
    by_cases hij : i = j
    · subst i
      rw [hj] at hi
      rcases (hmem v).mp hi with he | he
      · exact Or.inl he
      · exact Or.inr ⟨j, he⟩
    · rw [hne i hij] at hi
      exact Or.inr ⟨i, hi⟩
  · rintro (he | ⟨i, hi⟩)
    · refine ⟨j, ?_⟩
      change v ∈ (f j).support
      rw [hj]
      exact (hmem v).mpr (Or.inl he)
    · refine ⟨i, ?_⟩
      change v ∈ (f i).support
      by_cases hij : i = j
      · subst i
        rw [hj]
        exact (hmem v).mpr (Or.inr hi)
      · rw [hne i hij]
        exact hi

theorem exists_maximal (P0 : Partial c s t) :
    ∃ P : Partial c s t, ∀ Q : Partial c s t, (used c s t Q).card ≤ (used c s t P).card := by
  classical
  let n := Fintype.card V
  let R : ℕ → Prop := fun k => ∃ Q : Partial c s t, n - (used c s t Q).card = k
  have hex : ∃ k, R k := ⟨_, P0, rfl⟩
  obtain ⟨P, hP⟩ := Nat.find_spec hex
  refine ⟨P, fun Q => ?_⟩
  have hQ := Nat.find_min' hex (show R (n - (used c s t Q).card) from ⟨Q, rfl⟩)
  have hp : (used c s t P).card ≤ n := Finset.card_le_univ _
  have hq : (used c s t Q).card ≤ n := Finset.card_le_univ _
  omega

/-- Maximal-extension completion, with no Hall assumptions beyond the actual base paths. -/
theorem completes (P0 : Partial c s t) [Nonempty I]
    (hne : ∀ i, s i ≠ t i)
    (hbal : ∀ k, 2 * colorCard c k (Finset.univ : Finset V) + Fintype.card I ≤
      Fintype.card V + endpointCount c s t k) :
    ∃ P : Partial c s t, used c s t P = Finset.univ := by
  classical
  obtain ⟨P, hmax⟩ := exists_maximal c s t P0
  refine ⟨P, ?_⟩
  by_contra hn
  have hex : ∃ x : V, x ∉ used c s t P := by
    by_contra! h
    apply hn
    ext x
    simp [h x]
  obtain ⟨x, hx⟩ := hex
  have fresh : ∀ v, v ∉ used c s t P → ∀ i, v ∉ (P.walk i).support :=
    fun v hv i hi => hv ((mem_used c s t P v).mpr ⟨i, hi⟩)
  have ht : ∀ v, v ∉ used c s t P → ∀ i, Touch c (c v) (P.walk i) := by
    intro v hv i
    by_contra hn'
    obtain ⟨q, hq, hm⟩ :=
      insert_one c (P.walk i) (P.path i) (fresh v hv i) hn'
    have hd : Disjoint ({v} : Finset V) (used c s t P) :=
      Finset.disjoint_left.mpr (by simpa using hv)
    obtain ⟨Q, hQ⟩ := replace_path c s t P i {v} hd q hq
      (fun w => by simpa using hm w)
    have h := hmax Q
    rw [hQ, Finset.card_union_of_disjoint hd] at h
    have hcard : ({v} : Finset V).card = 1 := by simp
    omega
  have hmono : ∀ y, y ∉ used c s t P → c y = c x := by
    intro y hy
    by_contra hxy
    let i : I := Classical.choice inferInstance
    obtain ⟨q, hq, hm⟩ := insert_two c (P.walk i) (P.path i) (hne i)
      (fresh y hy i) (fresh x hx i) hxy (ht y hy i) (ht x hx i)
    have hd : Disjoint ({y, x} : Finset V) (used c s t P) := by
      apply Finset.disjoint_left.mpr
      intro v hv
      rcases (by simpa using hv : v = y ∨ v = x) with rfl | rfl
      · exact hy
      · exact hx
    obtain ⟨Q, hQ⟩ := replace_path c s t P i {y,x} hd q hq
      (fun v => by simpa [or_assoc] using hm v)
    have hh := hmax Q
    rw [hQ, Finset.card_union_of_disjoint hd] at hh
    have hp : 0 < ({y,x} : Finset V).card := Finset.card_pos.mpr ⟨x, by simp⟩
    omega
  let R := (Finset.univ : Finset V) \ used c s t P
  have hR : R.Nonempty := ⟨x, by simp [R, hx]⟩
  have hd : Disjoint (used c s t P) R := by
    apply Finset.disjoint_left.mpr
    intro v hv hr
    exact (Finset.mem_sdiff.mp hr).2 hv
  have he : used c s t P ∪ R = Finset.univ := by
    ext v
    by_cases hv : v ∈ used c s t P <;> simp [R, hv]
  have hcard := Finset.card_union_of_disjoint hd
  rw [he, Finset.card_univ] at hcard
  have hfilter : (Finset.univ : Finset V).filter (fun v => c v = c x) =
      ((used c s t P).filter (fun v => c v = c x)) ∪ R := by
    ext v
    by_cases hv : v ∈ used c s t P
    · simp [R, hv]
    · have hh := hmono v hv
      simp [R, hv, hh]
  have hdisj : Disjoint ((used c s t P).filter (fun v => c v = c x)) R := by
    apply Finset.disjoint_left.mpr
    intro v hv hr
    exact (Finset.disjoint_left.mp hd (Finset.mem_filter.mp hv).1) hr
  have hc : colorCard c (c x) (Finset.univ : Finset V) =
      colorCard c (c x) (used c s t P) + R.card := by
    unfold colorCard
    rw [hfilter, Finset.card_union_of_disjoint hdisj]
  have h_eq := partial_touch_eq c s t P (c x) (ht x hx)
  have h_ineq := hbal (c x)
  rw [hc] at h_ineq
  have hpos := Finset.card_pos.mpr hR
  omega

end P058
