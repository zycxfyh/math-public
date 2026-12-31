import IARCover1943Excess
import Mathlib.Algebra.BigOperators.Ring.Finset

open scoped BigOperators
namespace IARCover1943

abbrev Point := Fin 19
abbrev Blocks := Fin 257 → Finset Point

def pointCount (B : Blocks) (x : Point) : Nat :=
  ∑ b, if x ∈ B b then 1 else 0

def pairCount (B : Blocks) (x y : Point) : Nat :=
  ∑ b, if x ≠ y ∧ x ∈ B b ∧ y ∈ B b then 1 else 0

def tripleCount (B : Blocks) (x y z : Point) : Nat :=
  ∑ b, if x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
    x ∈ B b ∧ y ∈ B b ∧ z ∈ B b then 1 else 0

def Covers (B : Blocks) : Prop :=
  (∀ b, (B b).card = 4) ∧
  ∀ x y z : Point, x ≠ y → x ≠ z → y ≠ z →
    ∃ b, x ∈ B b ∧ y ∈ B b ∧ z ∈ B b

theorem sum_indicator (s : Finset Point) :
    (∑ x : Point, if x ∈ s then (1 : Nat) else 0) = s.card := by
  have hh : Finset.univ.filter (fun x : Point => x ∈ s) = s := by
    ext x
    simp
  rw [← Finset.sum_filter,hh]
  simp

theorem point_total (B : Blocks) (h : Covers B) :
    ∑ x, pointCount B x = 1028 := by
  unfold pointCount
  rw [Finset.sum_comm]
  rw [Finset.sum_const_nat (m := 4) (fun b _ => (sum_indicator (B b)).trans (h.1 b))]
  simp [Fintype.card_fin]

theorem pair_symm (B : Blocks) (x y : Point) :
    pairCount B x y = pairCount B y x := by
  unfold pairCount
  apply Finset.sum_congr rfl
  intro b _
  simp [and_comm,and_left_comm,ne_comm]

theorem pair_diag (B : Blocks) (x : Point) : pairCount B x x = 0 := by
  simp [pairCount]

theorem pair_row (B : Blocks) (h : Covers B) (x : Point) :
    ∑ y, pairCount B x y = 3 * pointCount B x := by
  unfold pairCount pointCount
  rw [Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  by_cases hx : x ∈ B b
  · have hfun : (fun y : Point =>
        if x ≠ y ∧ x ∈ B b ∧ y ∈ B b then (1 : Nat) else 0) =
        fun y => if y ∈ (B b).erase x then 1 else 0 := by
      funext y
      have he : (x ≠ y ∧ x ∈ B b ∧ y ∈ B b) ↔
          y ∈ (B b).erase x := by simp [hx,Finset.mem_erase,ne_comm]
      simp only [he]
    rw [hfun,sum_indicator,Finset.card_erase_of_mem hx,h.1 b,if_pos hx] <;> decide
  · simp [hx]

theorem triple_row (B : Blocks) (h : Covers B) (x y : Point) :
    (∑ z, tripleCount B x y z) = 2 * pairCount B x y := by
  unfold tripleCount pairCount
  rw [Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  by_cases hc : x ≠ y ∧ x ∈ B b ∧ y ∈ B b
  · obtain ⟨hxy,hx,hy⟩ := hc
    have hym : y ∈ (B b).erase x := by
      exact Finset.mem_erase.mpr ⟨hxy.symm,hy⟩
    have hfun : (fun z : Point =>
        if x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
          x ∈ B b ∧ y ∈ B b ∧ z ∈ B b then (1 : Nat) else 0) =
        fun z => if z ∈ ((B b).erase x).erase y then 1 else 0 := by
      funext z
      have he : (x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
        x ∈ B b ∧ y ∈ B b ∧ z ∈ B b) ↔
          z ∈ ((B b).erase x).erase y := by
        constructor
        · rintro ⟨_,hxz,hyz,_,_,hz⟩
          exact Finset.mem_erase.mpr ⟨hyz.symm,Finset.mem_erase.mpr ⟨hxz.symm,hz⟩⟩
        · intro hz
          obtain ⟨hzy,hz'⟩ := Finset.mem_erase.mp hz
          obtain ⟨hzx,hz''⟩ := Finset.mem_erase.mp hz'
          exact ⟨hxy,hzx.symm,hzy.symm,hx,hy,hz''⟩
      simp only [he]
    rw [hfun,sum_indicator,Finset.card_erase_of_mem hym,
      Finset.card_erase_of_mem hx,h.1 b,if_pos ⟨hxy,hx,hy⟩] <;> decide
  · have hzero : ∀ z : Point, ¬ (x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
          x ∈ B b ∧ y ∈ B b ∧ z ∈ B b) := by
      intro z hz
      exact hc ⟨hz.1,hz.2.2.2.1,hz.2.2.2.2.1⟩
    simp [hzero,hc]

theorem triple_lower (B : Blocks) (h : Covers B)
    {x y z : Point} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    1 ≤ tripleCount B x y z := by
  obtain ⟨b,hx,hy,hz⟩ := h.2 x y z hxy hxz hyz
  unfold tripleCount
  have hl := summand_le (fun b : Fin 257 =>
    if x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
       x ∈ B b ∧ y ∈ B b ∧ z ∈ B b then (1 : Nat) else 0) b
  simpa [hxy,hxz,hyz,hx,hy,hz] using hl

theorem pair_lower (B : Blocks) (h : Covers B)
    {x y : Point} (hxy : x ≠ y) : 9 ≤ pairCount B x y := by
  let s : Finset Point := (Finset.univ.erase x).erase y
  have hym : y ∈ Finset.univ.erase x :=
    Finset.mem_erase.mpr ⟨hxy.symm,Finset.mem_univ y⟩
  have hs : s.card = 17 := by
    dsimp [s]
    rw [Finset.card_erase_of_mem hym,Finset.card_erase_of_mem (Finset.mem_univ x)]
    decide
  have hl : (∑ z : Point, if z ∈ s then (1 : Nat) else 0) ≤
      ∑ z, tripleCount B x y z := by
    apply Finset.sum_le_sum
    intro z _
    by_cases hm : z ∈ s
    · rw [if_pos hm]
      have hzm := Finset.mem_erase.mp hm
      have hzx := (Finset.mem_erase.mp hzm.2).1
      exact triple_lower B h hxy hzx.symm hzm.1.symm
    · simp [hm]
  rw [sum_indicator,hs,triple_row B h] at hl
  omega

theorem point_lower (B : Blocks) (h : Covers B) (x : Point) :
    54 ≤ pointCount B x := by
  let s : Finset Point := Finset.univ.erase x
  have hs : s.card = 18 := by
    dsimp [s]
    rw [Finset.card_erase_of_mem (Finset.mem_univ x)]
    decide
  have hl : (∑ y : Point, 9 * (if y ∈ s then (1 : Nat) else 0)) ≤
      ∑ y, pairCount B x y := by
    apply Finset.sum_le_sum
    intro y _
    by_cases hm : y ∈ s
    · rw [if_pos hm]
      simpa using pair_lower B h (Finset.mem_erase.mp hm).1.symm
    · simp [hm]
  rw [← Finset.mul_sum,sum_indicator,hs,pair_row B h] at hl
  omega

end IARCover1943
