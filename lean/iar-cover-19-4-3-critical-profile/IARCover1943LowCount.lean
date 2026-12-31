import IARCover1943LowTriangles
import IARCover1943RepeatMass

open scoped BigOperators
namespace IARCover1943

def lowExcess (B : Blocks) (a b x y z : Point) : Nat :=
  if x ∈ lowSet a b ∧ y ∈ lowSet a b ∧ z ∈ lowSet a b then tripleExcess B x y z else 0

def lowSorted (B : Blocks) (a b x y z : Point) : Nat :=
  if x ∈ lowSet a b ∧ y ∈ lowSet a b ∧ z ∈ lowSet a b then sortedExcess B x y z else 0

theorem low_sorted_partition (B : Blocks) (a b x y z : Point) :
    lowExcess B a b x y z =
      lowSorted B a b x y z + lowSorted B a b x z y +
      lowSorted B a b y x z + lowSorted B a b y z x +
      lowSorted B a b z x y + lowSorted B a b z y x := by
  by_cases hx : x ∈ lowSet a b <;> by_cases hy : y ∈ lowSet a b <;>
    by_cases hz : z ∈ lowSet a b <;>
    simp [lowExcess,lowSorted,hx,hy,hz]
  exact sorted_partition B x y z

theorem low_ordered_six (B : Blocks) (a b : Point) :
    sum3 (lowExcess B a b) = 6 * sum3 (lowSorted B a b) := by
  have hh : sum3 (lowExcess B a b) = sum3 (fun x y z =>
      lowSorted B a b x y z + lowSorted B a b x z y +
      lowSorted B a b y x z + lowSorted B a b y z x +
      lowSorted B a b z x y + lowSorted B a b z y x) := by
    unfold sum3
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    apply Finset.sum_congr rfl
    intro z _
    exact low_sorted_partition B a b x y z
  simp only [sum3_add] at hh
  have h1 : sum3 (fun x y z => lowSorted B a b y z x) = sum3 (lowSorted B a b) := by
    calc
      _ = sum3 (fun x y z => lowSorted B a b x z y) := sum3_swap12 _
      _ = _ := sum3_swap23 _
  have h2 : sum3 (fun x y z => lowSorted B a b z x y) = sum3 (lowSorted B a b) := by
    calc
      _ = sum3 (fun x y z => lowSorted B a b y x z) := sum3_swap23 _
      _ = _ := sum3_swap12 _
  rw [sum3_swap12 (lowSorted B a b),sum3_swap23 (lowSorted B a b),
    sum3_swap13 (lowSorted B a b),h1,h2] at hh
  omega

/-- Split a finite sum between two distinguished points and all others. -/
theorem sum_low_partition (f : Point → Nat) {a b : Point} (hab : a ≠ b) :
    (∑ x, f x) = f a + f b + ∑ x ∈ lowSet a b, f x := by
  classical
  have h1 := Finset.sum_erase_add (Finset.univ : Finset Point) f (Finset.mem_univ a)
  have hb : b ∈ (Finset.univ : Finset Point).erase a :=
    Finset.mem_erase.mpr ⟨hab.symm,Finset.mem_univ b⟩
  have h2 := Finset.sum_erase_add (Finset.univ.erase a) f hb
  unfold lowSet
  omega

theorem low_excess_row (B : Blocks) (h : Covers B) {a b x : Point}
    (hab : a ≠ b) (hp : RegularPairs B a b)
    (hx : x ∈ lowSet a b) :
    (∑ y ∈ lowSet a b, ∑ z ∈ lowSet a b, tripleExcess B x y z)
      = 14 + 2 * tripleExcess B a b x := by
  obtain ⟨hxa,hxb⟩ := low_mem.mp hx
  have ha : ∑ z, tripleExcess B x a z = 1 :=
    ordinary_excess_row B h hxa (ordinary_of_low B hp hxa hxb hxa)
  have hb : ∑ z, tripleExcess B x b z = 1 :=
    ordinary_excess_row B h hxb (ordinary_of_low B hp hxa hxb hxb)
  have hr : ∑ y, ∑ z, tripleExcess B x y z = 18 := by
    have hy : ∀ y : Point, (∑ z, tripleExcess B x y z) =
        if y = x then 0 else 1 := by
      intro y
      by_cases hyx : y = x
      · subst y
        have hz : ∀ z, tripleExcess B x x z = 0 := fun z => excess_zero_repeat B x x z (Or.inl rfl)
        simp [hz]
      · rw [if_neg hyx]
        exact ordinary_excess_row B h (Ne.symm hyx) (ordinary_of_low B hp hxa hxb (Ne.symm hyx))
    simp_rw [hy]
    have hf : (fun y : Point => if y = x then (0 : Nat) else 1) =
        fun y => if y ∈ Finset.univ.erase x then 1 else 0 := by
      funext y
      by_cases he : y = x <;> simp [he]
    rw [hf,sum_indicator,Finset.card_erase_of_mem (Finset.mem_univ x)]
    decide
  have hA := sum_low_partition (tripleExcess B x a) hab
  have hB := sum_low_partition (tripleExcess B x b) hab
  rw [ha,excess_zero_repeat B x a a (Or.inr (Or.inr rfl)),excess_swap23 B x a b] at hA
  rw [hb,excess_zero_repeat B x b b (Or.inr (Or.inr rfl))] at hB
  have hsplit := sum_low_partition (fun y => ∑ z, tripleExcess B x y z) hab
  rw [hr,ha,hb] at hsplit
  have hrow : ∀ y : Point, (∑ z, tripleExcess B x y z) =
      tripleExcess B x y a + tripleExcess B x y b +
        ∑ z ∈ lowSet a b, tripleExcess B x y z :=
    fun y => sum_low_partition (tripleExcess B x y) hab
  have hs : ∑ y ∈ lowSet a b, ∑ z, tripleExcess B x y z =
      (∑ y ∈ lowSet a b, tripleExcess B x a y) +
      (∑ y ∈ lowSet a b, tripleExcess B x b y) +
      ∑ y ∈ lowSet a b, ∑ z ∈ lowSet a b, tripleExcess B x y z := by
    simp_rw [hrow]
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib]
    have hcolA : (∑ y ∈ lowSet a b, tripleExcess B x y a) =
        ∑ y ∈ lowSet a b, tripleExcess B x a y := by
      apply Finset.sum_congr rfl
      intro y _
      exact excess_swap23 B x y a
    have hcolB : (∑ y ∈ lowSet a b, tripleExcess B x y b) =
        ∑ y ∈ lowSet a b, tripleExcess B x b y := by
      apply Finset.sum_congr rfl
      intro y _
      exact excess_swap23 B x y b
    rw [hcolA,hcolB]
  rw [excess_swap23 B x b a,excess_swap12 B x a b,excess_swap23 B a x b] at hA hB
  rw [hs] at hsplit
  omega

theorem critical_low_count (B : Blocks) (h : Covers B) :
    ∃ a b : Point, a ≠ b ∧ pairCount B a b = 12 ∧ RegularPairs B a b ∧
      (∑ x : Point, ∑ y : Point, ∑ z : Point,
        if x ∈ lowSet a b ∧ y ∈ lowSet a b ∧ z ∈ lowSet a b ∧
          x < y ∧ y < z ∧ tripleCount B x y z = 2 then (1 : Nat) else 0) = 42 := by
  obtain ⟨a,b,hab,_,_,_,habc,hp⟩ := critical_profile B h
  refine ⟨a,b,hab,habc,hp,?_⟩
  have hfilter : ∀ f : Point → Nat,
      (∑ x, if x ∈ lowSet a b then f x else 0) = ∑ x ∈ lowSet a b, f x := by
    intro f
    rw [← Finset.sum_filter]
    have hf : (Finset.univ : Finset Point).filter (fun x => x ∈ lowSet a b) = lowSet a b := by
      ext x
      simp
    rw [hf]
  have hs : sum3 (lowExcess B a b) =
      ∑ x ∈ lowSet a b, ∑ y ∈ lowSet a b, ∑ z ∈ lowSet a b, tripleExcess B x y z := by
    unfold sum3 lowExcess
    rw [← hfilter (fun x => ∑ y ∈ lowSet a b, ∑ z ∈ lowSet a b, tripleExcess B x y z)]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : x ∈ lowSet a b
    · simp only [hx,true_and,if_true]
      rw [← hfilter (fun y => ∑ z ∈ lowSet a b, tripleExcess B x y z)]
      apply Finset.sum_congr rfl
      intro y _
      by_cases hy : y ∈ lowSet a b
      · simp only [hy,true_and,if_true]
        exact hfilter (tripleExcess B x y)
      · simp [hy]
    · simp [hx]
  have he : ∑ x ∈ lowSet a b, tripleExcess B a b x = 7 := by
    have hh := sum_low_partition (tripleExcess B a b) hab
    have hr := excess_row B h hab
    rw [habc] at hr
    rw [excess_zero_repeat B a b a (Or.inr (Or.inl rfl)),
      excess_zero_repeat B a b b (Or.inr (Or.inr rfl))] at hh
    omega
  have hc : (lowSet a b).card = 17 := by
    unfold lowSet
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm,Finset.mem_univ b⟩),
      Finset.card_erase_of_mem (Finset.mem_univ a)]
    decide
  have hm : sum3 (lowExcess B a b) = 252 := by
    rw [hs]
    calc
      _ = ∑ x ∈ lowSet a b, (14 + 2 * tripleExcess B a b x) := by
        apply Finset.sum_congr rfl
        intro x hx
        exact low_excess_row B h hab hp hx
      _ = 252 := by rw [Finset.sum_add_distrib,← Finset.mul_sum,he]; simp [hc]
  have hh := low_ordered_six B a b
  rw [hm] at hh
  have hf : ∀ x y z : Point, lowSorted B a b x y z =
      if x ∈ lowSet a b ∧ y ∈ lowSet a b ∧ z ∈ lowSet a b ∧
          x < y ∧ y < z ∧ tripleCount B x y z = 2 then 1 else 0 := by
    intro x y z
    unfold lowSorted
    rw [sortedExcess_is_indicator B h]
    by_cases hx : x ∈ lowSet a b <;> by_cases hy : y ∈ lowSet a b <;>
      by_cases hz : z ∈ lowSet a b <;> simp [hx,hy,hz]
  unfold sum3 at hh
  simp_rw [hf] at hh
  omega

end IARCover1943
