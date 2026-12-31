import IARCover1943TripleExcess

open scoped BigOperators
namespace IARCover1943

def sum3 (f : Point → Point → Point → Nat) : Nat := ∑ x, ∑ y, ∑ z, f x y z

theorem sum3_add (f g : Point → Point → Point → Nat) :
    sum3 (fun x y z => f x y z + g x y z) = sum3 f + sum3 g := by
  simp only [sum3,Finset.sum_add_distrib]

theorem sum3_swap12 (f : Point → Point → Point → Nat) :
    sum3 (fun x y z => f y x z) = sum3 f := by
  unfold sum3
  rw [Finset.sum_comm]

theorem sum3_swap23 (f : Point → Point → Point → Nat) :
    sum3 (fun x y z => f x z y) = sum3 f := by
  unfold sum3
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_comm]

theorem sum3_swap13 (f : Point → Point → Point → Nat) :
    sum3 (fun x y z => f z y x) = sum3 f := by
  calc
    _ = sum3 (fun x y z => f z x y) := sum3_swap12 _
    _ = sum3 (fun x y z => f y x z) := sum3_swap23 _
    _ = _ := sum3_swap12 _

theorem triple_total (B : Blocks) (h : Covers B) :
    sum3 (tripleCount B) = 6168 := by
  have hr : ∀ x : Point,
      (∑ y, ∑ z, tripleCount B x y z) = 6 * pointCount B x := by
    intro x
    simp_rw [triple_row B h]
    rw [← Finset.mul_sum,pair_row B h]
    omega
  unfold sum3
  simp_rw [hr]
  rw [← Finset.mul_sum,point_total B h] <;> decide

theorem triple_base_total : sum3 tripleBase = 5814 := by
  have hr : ∀ x : Point, (∑ y, ∑ z, tripleBase x y z) = 306 := by
    intro x
    let s : Finset Point := Finset.univ.erase x
    have hs : s.card = 18 := by
      dsimp [s]
      rw [Finset.card_erase_of_mem (Finset.mem_univ x)]
      decide
    have hf : (fun y : Point => ∑ z, tripleBase x y z) =
        fun y => 17 * (if y ∈ s then (1 : Nat) else 0) := by
      funext y
      by_cases hxy : x = y
      · subst y
        simp [tripleBase,s]
      · have hn : y ≠ x := Ne.symm hxy
        have hm : y ∈ s := Finset.mem_erase.mpr ⟨hn,Finset.mem_univ y⟩
        rw [triple_base_row hxy,if_pos hm] <;> decide
    rw [hf,← Finset.mul_sum,sum_indicator,hs] <;> decide
  unfold sum3
  rw [Finset.sum_const_nat (m := 306) (fun x _ => hr x)]
  simp [Fintype.card_fin]

theorem total_excess_ordered (B : Blocks) (h : Covers B) :
    sum3 (tripleExcess B) = 354 := by
  have hh : sum3 (fun x y z => tripleBase x y z + tripleExcess B x y z) = 6168 := by
    unfold sum3
    simp_rw [triple_restore B h]
    exact triple_total B h
  rw [sum3_add,triple_base_total] at hh
  omega

/-- The strictly sorted representative of each three-element subset; the
    summand is one exactly when that triple occurs twice in the covering. -/
def sortedExcess (B : Blocks) (x y z : Point) : Nat :=
  if x < y ∧ y < z then tripleExcess B x y z else 0

theorem sorted_partition (B : Blocks) (x y z : Point) :
    tripleExcess B x y z =
      sortedExcess B x y z + sortedExcess B x z y +
      sortedExcess B y x z + sortedExcess B y z x +
      sortedExcess B z x y + sortedExcess B z y x := by
  have h1 := excess_swap23 B x y z
  have h2 := excess_swap12 B x y z
  have h3 := excess_swap23 B y x z
  have h4 := excess_swap12 B x z y
  have h5 := excess_swap23 B z x y
  have h13 : tripleExcess B z y x = tripleExcess B x y z :=
    h5.symm.trans (h4.symm.trans h1.symm)
  simp only [sortedExcess, ← h1, ← h2, ← h3, ← h4, h13]
  by_cases he : x = y ∨ x = z ∨ y = z
  · have hz := excess_zero_repeat B x y z he
    simp [hz]
  · have hxy : x ≠ y := fun h => he (Or.inl h)
    have hxz : x ≠ z := fun h => he (Or.inr (Or.inl h))
    have hyz : y ≠ z := fun h => he (Or.inr (Or.inr h))
    rcases lt_or_gt_of_ne hxy with hxy | hyx
    · rcases lt_or_gt_of_ne hyz with hyz | hzy
      · have hxz := lt_trans hxy hyz
        simp [hxy,hyz,hxz,not_lt_of_ge hxy.le,not_lt_of_ge hyz.le,not_lt_of_ge hxz.le]
      · rcases lt_or_gt_of_ne hxz with hxz | hzx
        · simp [hxy,hzy,hxz,not_lt_of_ge hxy.le,not_lt_of_ge hzy.le,not_lt_of_ge hxz.le]
        · simp [hxy,hzy,hzx,not_lt_of_ge hxy.le,not_lt_of_ge hzy.le,not_lt_of_ge hzx.le]
    · rcases lt_or_gt_of_ne hxz with hxz | hzx
      · have hyz := lt_trans hyx hxz
        simp [hyx,hxz,hyz,not_lt_of_ge hyx.le,not_lt_of_ge hxz.le,not_lt_of_ge hyz.le]
      · rcases lt_or_gt_of_ne hyz with hyz | hzy
        · simp [hyx,hzx,hyz,not_lt_of_ge hyx.le,not_lt_of_ge hzx.le,not_lt_of_ge hyz.le]
        · simp [hyx,hzx,hzy,not_lt_of_ge hyx.le,not_lt_of_ge hzx.le,not_lt_of_ge hzy.le]

theorem ordered_six_sorted (B : Blocks) :
    sum3 (tripleExcess B) = 6 * sum3 (sortedExcess B) := by
  have hh : sum3 (tripleExcess B) = sum3 (fun x y z =>
      sortedExcess B x y z + sortedExcess B x z y +
      sortedExcess B y x z + sortedExcess B y z x +
      sortedExcess B z x y + sortedExcess B z y x) := by
    unfold sum3
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    apply Finset.sum_congr rfl
    intro z _
    exact sorted_partition B x y z
  simp only [sum3_add] at hh
  have h1 : sum3 (fun x y z => sortedExcess B y z x) = sum3 (sortedExcess B) := by
    calc
      _ = sum3 (fun x y z => sortedExcess B x z y) := sum3_swap12 _
      _ = _ := sum3_swap23 _
  have h2 : sum3 (fun x y z => sortedExcess B z x y) = sum3 (sortedExcess B) := by
    calc
      _ = sum3 (fun x y z => sortedExcess B y x z) := sum3_swap23 _
      _ = _ := sum3_swap12 _
  rw [sum3_swap12 (sortedExcess B), sum3_swap23 (sortedExcess B), 
    sum3_swap13 (sortedExcess B), h1, h2] at hh
  omega

theorem exact_repeated_triples (B : Blocks) (h : Covers B) :
    sum3 (sortedExcess B) = 59 := by
  have hh := total_excess_ordered B h
  rw [ordered_six_sorted B] at hh
  omega

theorem sortedExcess_is_indicator (B : Blocks) (h : Covers B) (x y z : Point) :
    sortedExcess B x y z = if x < y ∧ y < z ∧ tripleCount B x y z = 2 then 1 else 0 := by
  by_cases hs : x < y ∧ y < z
  · have hd : x ≠ y ∧ x ≠ z ∧ y ≠ z :=
      ⟨ne_of_lt hs.1, ne_of_lt (lt_trans hs.1 hs.2), ne_of_lt hs.2⟩
    have hr := triple_restore B h x y z
    simp only [tripleBase,if_pos hd] at hr
    have he := all_excess_binary B h x y z
    have hl : x < y := hs.1
    have hl' : y < z := hs.2
    simp only [sortedExcess,hl,hl',true_and,if_true]
    split <;> omega
  · have hn : ¬(x < y ∧ y < z ∧ tripleCount B x y z = 2) :=
      fun ht => hs ⟨ht.1,ht.2.1⟩
    simp [sortedExcess,hs,hn]

/-- Literal count of strictly increasing triples repeated exactly twice. -/
theorem exact_repeat_count (B : Blocks) (h : Covers B) :
    (∑ x : Point, ∑ y : Point, ∑ z : Point,
      if x < y ∧ y < z ∧ tripleCount B x y z = 2 then (1 : Nat) else 0) = 59 := by
  simp_rw [← sortedExcess_is_indicator B h]
  exact exact_repeated_triples B h

end IARCover1943
