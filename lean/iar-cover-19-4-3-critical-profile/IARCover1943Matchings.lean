import IARCover1943TripleExcess

open scoped BigOperators
namespace IARCover1943

def exceptionalSet (B : Blocks) (a b : Point) : Finset Point :=
  Finset.univ.filter (fun x => tripleExcess B a b x = 1)

def lowSet (a b : Point) : Finset Point := (Finset.univ.erase a).erase b

def gapSet (B : Blocks) (a b : Point) : Finset Point :=
  lowSet a b \ exceptionalSet B a b

def RegularPairs (B : Blocks) (a b : Point) : Prop :=
  ∀ x y, x ≠ y →
    ¬ ((x = a ∧ y = b) ∨ (x = b ∧ y = a)) → pairCount B x y = 9

theorem exceptional_card (B : Blocks) (h : Covers B) {a b : Point}
    (hab : a ≠ b) (hp : pairCount B a b = 12) :
    (exceptionalSet B a b).card = 7 := by
  have hr := excess_row B h hab
  rw [hp] at hr
  have hf : tripleExcess B a b = fun x =>
      if x ∈ exceptionalSet B a b then 1 else 0 := by
    funext x
    have hb := all_excess_binary B h a b x
    by_cases he : tripleExcess B a b x = 1
    · simp [exceptionalSet,he]
    · have hz : tripleExcess B a b x = 0 := by omega
      simp [exceptionalSet,hz]
  rw [hf,sum_indicator] at hr
  omega

theorem low_mem {a b x : Point} : x ∈ lowSet a b ↔ x ≠ a ∧ x ≠ b := by
  simp [lowSet,Finset.mem_erase,and_comm]

theorem exceptional_subset (B : Blocks) (a b : Point) :
    exceptionalSet B a b ⊆ lowSet a b := by
  intro x hx
  have he : tripleExcess B a b x = 1 := (Finset.mem_filter.mp hx).2
  apply low_mem.mpr
  constructor
  · intro hxa
    have hz := excess_zero_repeat B a b x (Or.inr (Or.inl hxa.symm))
    omega
  · intro hxb
    have hz := excess_zero_repeat B a b x (Or.inr (Or.inr hxb.symm))
    omega

theorem gap_card (B : Blocks) (h : Covers B) {a b : Point}
    (hab : a ≠ b) (hp : pairCount B a b = 12) :
    (gapSet B a b).card = 10 := by
  have hlow : (lowSet a b).card = 17 := by
    unfold lowSet
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm,Finset.mem_univ b⟩),
      Finset.card_erase_of_mem (Finset.mem_univ a)]
    decide
  unfold gapSet
  rw [Finset.card_sdiff_of_subset (exceptional_subset B a b),hlow,exceptional_card B h hab hp] <;> decide

theorem gap_mem (B : Blocks) (h : Covers B) {a b x : Point} :
    x ∈ gapSet B a b ↔ x ≠ a ∧ x ≠ b ∧ tripleExcess B a b x = 0 := by
  have hb := all_excess_binary B h a b x
  simp only [gapSet,Finset.mem_sdiff,low_mem,exceptionalSet,Finset.mem_filter,
    Finset.mem_univ,true_and]
  constructor
  · rintro ⟨⟨ha,hb'⟩,he⟩
    exact ⟨ha,hb',by omega⟩
  · rintro ⟨ha,hb',he⟩
    exact ⟨⟨ha,hb'⟩,by omega⟩

theorem gap_swap (B : Blocks) (h : Covers B) (a b : Point) :
    gapSet B a b = gapSet B b a := by
  ext x
  rw [gap_mem B h,gap_mem B h,excess_swap12 B a b x]
  constructor <;> rintro ⟨ha,hb,hz⟩ <;> exact ⟨hb,ha,hz⟩

theorem ordinary_of_low (B : Blocks) {a b x y : Point}
    (hp : RegularPairs B a b) (hxa : x ≠ a) (hxb : x ≠ b) (hxy : x ≠ y) :
    pairCount B x y = 9 := by
  apply hp x y hxy
  rintro (⟨he,_⟩ | ⟨he,_⟩)
  · exact hxa he
  · exact hxb he

/-- Every gap has one distinct partner via a repeated triple with a;
    that partner lies in the same gap set. Symmetry of the relation
    follows from excess_swap23, so this is a perfect matching. -/
theorem matching_at_a (B : Blocks) (h : Covers B) {a b : Point}
    (hp : RegularPairs B a b) {x : Point} (hx : x ∈ gapSet B a b) :
    ∃ y, y ∈ gapSet B a b ∧ y ≠ x ∧ tripleExcess B a x y = 1 ∧
      ∀ z, tripleExcess B a x z = 1 → z = y := by
  obtain ⟨hxa,hxb,hx0⟩ := (gap_mem B h).mp hx
  have hax : pairCount B a x = 9 := by
    rw [pair_symm B a x]
    exact ordinary_of_low B hp hxa hxb hxa
  obtain ⟨y,hy,huniq⟩ := unique_positive_in_unit_row
    (tripleExcess B a x) (ordinary_excess_row B h hxa.symm hax)
  have hya : y ≠ a := by
    intro he
    have hz := excess_zero_repeat B a x y (Or.inr (Or.inl he.symm))
    omega
  have hyx : y ≠ x := by
    intro he
    have hz := excess_zero_repeat B a x y (Or.inr (Or.inr he.symm))
    omega
  have hyb : y ≠ b := by
    intro he
    subst y
    rw [excess_swap23 B a x b,hx0] at hy
    omega
  have hay : pairCount B a y = 9 := by
    rw [pair_symm B a y]
    exact ordinary_of_low B hp hya hyb hya
  have hr := ordinary_excess_row B h hya.symm hay
  have hm := pair_le (tripleExcess B a y) hxb
  rw [hr,← excess_swap23 B a x y,hy] at hm
  have hy0 : tripleExcess B a b y = 0 := by
    rw [excess_swap23 B a b y]
    omega
  refine ⟨y,(gap_mem B h).mpr ⟨hya,hyb,hy0⟩,hyx,hy,?_⟩
  intro z hz
  by_contra hn
  have hh := huniq z hn
  omega

theorem matching_disjoint (B : Blocks) (h : Covers B) {a b x y : Point}
    (hab : a ≠ b) (hp : RegularPairs B a b) (hx : x ∈ gapSet B a b)
    (hxy : x ≠ y) :
    ¬ (tripleExcess B a x y = 1 ∧ tripleExcess B b x y = 1) := by
  obtain ⟨hxa,hxb,_⟩ := (gap_mem B h).mp hx
  have hr := ordinary_excess_row B h hxy (ordinary_of_low B hp hxa hxb hxy)
  have hm := pair_le (tripleExcess B x y) hab
  rw [hr,excess_swap23 B x y a,excess_swap12 B x a y,
    excess_swap23 B x y b,excess_swap12 B x b y] at hm
  omega

theorem matching_symm (B : Blocks) (a x y : Point) :
    tripleExcess B a x y = 1 ↔ tripleExcess B a y x = 1 := by
  rw [excess_swap23 B a x y]

theorem regular_swap (B : Blocks) {a b : Point} (hp : RegularPairs B a b) :
    RegularPairs B b a := by
  intro x y hxy hn
  apply hp x y hxy
  intro he
  exact hn (he.elim Or.inr Or.inl)

/-- Necessary pair of disjoint perfect matchings on ten gaps, with
    seven other low vertices in repeated triples containing both high points. -/
theorem critical_matchings (B : Blocks) (h : Covers B) :
    ∃ a b : Point, a ≠ b ∧ (exceptionalSet B a b).card = 7 ∧
      (gapSet B a b).card = 10 ∧
      (∀ x ∈ gapSet B a b, ∃ y, y ∈ gapSet B a b ∧ y ≠ x ∧
        tripleExcess B a x y = 1 ∧ ∀ z, tripleExcess B a x z = 1 → z = y) ∧
      (∀ x ∈ gapSet B a b, ∃ y, y ∈ gapSet B a b ∧ y ≠ x ∧
        tripleExcess B b x y = 1 ∧ ∀ z, tripleExcess B b x z = 1 → z = y) ∧
      (∀ x ∈ gapSet B a b, ∀ y, x ≠ y →
        ¬ (tripleExcess B a x y = 1 ∧ tripleExcess B b x y = 1)) := by
  obtain ⟨a,b,hab,_,_,_,habc,hp⟩ := critical_profile B h
  refine ⟨a,b,hab,exceptional_card B h hab habc,gap_card B h hab habc,?_,?_,?_⟩
  · intro x hx
    exact matching_at_a B h hp hx
  · intro x hx
    rw [gap_swap B h a b] at hx ⊢
    exact matching_at_a B h (regular_swap B hp) hx
  · intro x hx y hxy
    exact matching_disjoint B h hab hp hx hxy

end IARCover1943
