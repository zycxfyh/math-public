import IARCover1943Terminal

open scoped BigOperators
namespace IARCover1943

def tripleBase (x y z : Point) : Nat :=
  if x ≠ y ∧ x ≠ z ∧ y ≠ z then 1 else 0

def tripleExcess (B : Blocks) (x y z : Point) : Nat :=
  tripleCount B x y z - tripleBase x y z

theorem triple_restore (B : Blocks) (h : Covers B) (x y z : Point) :
    tripleBase x y z + tripleExcess B x y z = tripleCount B x y z := by
  have hb : tripleBase x y z ≤ tripleCount B x y z := by
    by_cases hd : x ≠ y ∧ x ≠ z ∧ y ≠ z
    · simp only [tripleBase,if_pos hd]
      exact triple_lower B h hd.1 hd.2.1 hd.2.2
    · simp [tripleBase,hd]
  unfold tripleExcess
  omega

theorem triple_swap12 (B : Blocks) (x y z : Point) :
    tripleCount B x y z = tripleCount B y x z := by
  unfold tripleCount
  apply Finset.sum_congr rfl
  intro b _
  simp [and_assoc,and_comm,and_left_comm,ne_comm]

theorem triple_swap23 (B : Blocks) (x y z : Point) :
    tripleCount B x y z = tripleCount B x z y := by
  unfold tripleCount
  apply Finset.sum_congr rfl
  intro b _
  simp [and_assoc,and_comm,and_left_comm,ne_comm]

theorem excess_swap12 (B : Blocks) (x y z : Point) :
    tripleExcess B x y z = tripleExcess B y x z := by
  unfold tripleExcess
  rw [triple_swap12 B x y z]
  simp [tripleBase,and_assoc,and_comm,and_left_comm,ne_comm]

theorem excess_swap23 (B : Blocks) (x y z : Point) :
    tripleExcess B x y z = tripleExcess B x z y := by
  unfold tripleExcess
  rw [triple_swap23 B x y z]
  simp [tripleBase,and_assoc,and_comm,and_left_comm,ne_comm]

theorem excess_zero_repeat (B : Blocks) (x y z : Point)
    (h : x = y ∨ x = z ∨ y = z) : tripleExcess B x y z = 0 := by
  rcases h with rfl | rfl | rfl <;> simp [tripleExcess,tripleCount,tripleBase]

theorem triple_base_row {x y : Point} (hxy : x ≠ y) :
    ∑ z, tripleBase x y z = 17 := by
  let s : Finset Point := (Finset.univ.erase x).erase y
  have hym : y ∈ Finset.univ.erase x :=
    Finset.mem_erase.mpr ⟨hxy.symm,Finset.mem_univ y⟩
  have hs : s.card = 17 := by
    dsimp [s]
    rw [Finset.card_erase_of_mem hym,Finset.card_erase_of_mem (Finset.mem_univ x)]
    decide
  have hf : tripleBase x y = fun z => if z ∈ s then 1 else 0 := by
    funext z
    have hp : (x ≠ y ∧ x ≠ z ∧ y ≠ z) ↔ z ∈ s := by
      constructor
      · intro hz
        exact Finset.mem_erase.mpr ⟨hz.2.2.symm,Finset.mem_erase.mpr
          ⟨hz.2.1.symm,Finset.mem_univ z⟩⟩
      · intro hz
        obtain ⟨hzy,hz'⟩ := Finset.mem_erase.mp hz
        exact ⟨hxy,(Finset.mem_erase.mp hz').1.symm,hzy.symm⟩
    simp only [tripleBase,hp]
  rw [hf,sum_indicator,hs]

theorem excess_row (B : Blocks) (h : Covers B) {x y : Point} (hxy : x ≠ y) :
    17 + (∑ z, tripleExcess B x y z) = 2 * pairCount B x y := by
  have hh : (∑ z, (tripleBase x y z + tripleExcess B x y z)) =
      2 * pairCount B x y := by
    simp_rw [triple_restore B h]
    exact triple_row B h x y
  rw [Finset.sum_add_distrib,triple_base_row hxy] at hh
  exact hh

theorem ordinary_excess_row (B : Blocks) (h : Covers B) {x y : Point}
    (hxy : x ≠ y) (hp : pairCount B x y = 9) :
    ∑ z, tripleExcess B x y z = 1 := by
  have hh := excess_row B h hxy
  rw [hp] at hh
  omega

theorem unique_positive_in_unit_row (f : Point → Nat) (h : ∑ z, f z = 1) :
    ∃ z, f z = 1 ∧ ∀ w, w ≠ z → f w = 0 := by
  have hp : ∃ z, 0 < f z := by
    by_contra hn
    have hz : ∀ z, f z = 0 := by
      intro z
      by_contra hz
      exact hn ⟨z,Nat.pos_of_ne_zero hz⟩
    simp [hz] at h
  obtain ⟨z,hz⟩ := hp
  have hl := summand_le f z
  rw [h] at hl
  have hz1 : f z = 1 := by omega
  refine ⟨z,hz1,?_⟩
  intro w hw
  have hzw := pair_le f hw.symm
  rw [h,hz1] at hzw
  omega

theorem ordinary_excess_bound (B : Blocks) (h : Covers B) {x y : Point}
    (hxy : x ≠ y) (hp : pairCount B x y = 9) (z : Point) :
    tripleExcess B x y z ≤ 1 := by
  have hh := summand_le (tripleExcess B x y) z
  rwa [ordinary_excess_row B h hxy hp] at hh

/-- Every three-element subset occurs in either one or two blocks
    of a hypothetical critical covering. The diagonal convention gives
    the bound on all ordered triples, including repeated arguments. -/
theorem all_excess_binary (B : Blocks) (h : Covers B) (x y z : Point) :
    tripleExcess B x y z ≤ 1 := by
  by_cases hxy : x = y
  · rw [excess_zero_repeat B x y z (Or.inl hxy)]
    decide
  by_cases hxz : x = z
  · rw [excess_zero_repeat B x y z (Or.inr (Or.inl hxz))]
    decide
  by_cases hyz : y = z
  · rw [excess_zero_repeat B x y z (Or.inr (Or.inr hyz))]
    decide
  obtain ⟨a,b,hab,_,_,_,_,hp⟩ := critical_profile B h
  by_cases he : (x = a ∧ y = b) ∨ (x = b ∧ y = a)
  · have hn : ¬ ((x = a ∧ z = b) ∨ (x = b ∧ z = a)) := by
      intro ht
      rcases he with ⟨hxa,hyb⟩ | ⟨hxb,hya⟩ <;>
        rcases ht with ⟨hxa',hzb⟩ | ⟨hxb',hza⟩
      · exact hyz (hyb.trans hzb.symm)
      · exact hab (hxa.symm.trans hxb')
      · exact hab (hxa'.symm.trans hxb)
      · exact hyz (hya.trans hza.symm)
    rw [excess_swap23 B x y z]
    exact ordinary_excess_bound B h hxz (hp x z hxz hn) y
  · exact ordinary_excess_bound B h hxy (hp x y hxy he) z

theorem triple_multiplicity_le_two (B : Blocks) (h : Covers B) (x y z : Point) :
    tripleCount B x y z ≤ 2 := by
  have hb : tripleBase x y z ≤ 1 := by unfold tripleBase; split <;> decide
  have he := all_excess_binary B h x y z
  have hr := triple_restore B h x y z
  omega

end IARCover1943
