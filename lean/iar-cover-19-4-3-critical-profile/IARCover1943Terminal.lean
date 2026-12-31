import IARCover1943Incidence

open scoped BigOperators
namespace IARCover1943

def basePair (x y : Point) : Nat := if x = y then 0 else 9

def pointExcess (B : Blocks) (x : Point) := pointCount B x - 54
def pairExcess (B : Blocks) (x y : Point) := pairCount B x y - basePair x y

theorem point_restore (B : Blocks) (h : Covers B) (x : Point) :
    54 + pointExcess B x = pointCount B x := by
  have hh := point_lower B h x
  unfold pointExcess
  omega

theorem pair_restore (B : Blocks) (h : Covers B) (x y : Point) :
    basePair x y + pairExcess B x y = pairCount B x y := by
  have hh : basePair x y ≤ pairCount B x y := by
    by_cases hxy : x = y
    · simp [basePair,hxy]
    · simp only [basePair,if_neg hxy]
      exact pair_lower B h hxy
  unfold pairExcess
  omega

theorem base_row (x : Point) : ∑ y, basePair x y = 162 := by
  let s : Finset Point := Finset.univ.erase x
  have hs : s.card = 18 := by
    dsimp [s]
    rw [Finset.card_erase_of_mem (Finset.mem_univ x)]
    decide
  have hf : basePair x = fun y =>
      9 * (if y ∈ s then (1 : Nat) else 0) := by
    funext y
    by_cases he : x = y
    · subst y
      simp [basePair,s]
    · simp [basePair,s,he,Ne.symm he]
  rw [hf,← Finset.mul_sum,sum_indicator,hs] <;> decide

theorem point_excess_total (B : Blocks) (h : Covers B) :
    ∑ x, pointExcess B x = 2 := by
  have hh : (∑ x : Point, (54 + pointExcess B x)) = 1028 := by
    simp_rw [point_restore B h]
    exact point_total B h
  rw [Finset.sum_add_distrib] at hh
  have hc : (∑ _x : Point, (54 : Nat)) = 1026 := by decide
  rw [hc] at hh
  omega

theorem pair_excess_row (B : Blocks) (h : Covers B) (x : Point) :
    ∑ y, pairExcess B x y = 3 * pointExcess B x := by
  have hh : (∑ y, (basePair x y + pairExcess B x y)) =
      3 * pointCount B x := by
    simp_rw [pair_restore B h]
    exact pair_row B h x
  rw [Finset.sum_add_distrib,base_row] at hh
  have hr := point_restore B h x
  omega

theorem pair_excess_symm (B : Blocks) (x y : Point) :
    pairExcess B x y = pairExcess B y x := by
  unfold pairExcess
  rw [pair_symm B x y]
  by_cases he : x = y
  · subst y
    rfl
  · simp [basePair,he,Ne.symm he]

theorem pair_excess_diag (B : Blocks) (x : Point) :
    pairExcess B x x = 0 := by simp [pairExcess,basePair,pair_diag]

/-- Necessary incidence profile at the Schönheim bound: a labelled list of
    257 four-point blocks covering every triple. Repeated blocks are allowed,
    so the statement also applies to any 257-element covering family. -/
theorem critical_profile (B : Blocks) (h : Covers B) :
    ∃ a b : Point, a ≠ b ∧ pointCount B a = 55 ∧
      pointCount B b = 55 ∧
      (∀ x, x ≠ a → x ≠ b → pointCount B x = 54) ∧
      pairCount B a b = 12 ∧
      (∀ x y, x ≠ y →
        ¬ ((x = a ∧ y = b) ∨ (x = b ∧ y = a)) →
        pairCount B x y = 9) := by
  obtain ⟨a,b,hn,ha,hb,hz,hab,hg⟩ :=
    unique_excess_pair (pointExcess B) (pairExcess B)
      (point_excess_total B h) (pair_excess_symm B)
      (pair_excess_diag B) (pair_excess_row B h)
  refine ⟨a,b,hn,?_,?_,?_,?_,?_⟩
  · have hr := point_restore B h a
    omega
  · have hr := point_restore B h b
    omega
  · intro x hxa hxb
    have hx := hz x hxa hxb
    have hr := point_restore B h x
    omega
  · have hr := pair_restore B h a b
    simp only [basePair,if_neg hn] at hr
    omega
  · intro x y hxy hnon
    have he := hg x y hnon
    have hr := pair_restore B h x y
    simp only [basePair,if_neg hxy] at hr
    omega

end IARCover1943
