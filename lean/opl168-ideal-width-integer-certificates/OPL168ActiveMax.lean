/- UNCOMPILED: maximize finite active count, no topology/LP solver. -/
import OPL168Boundary
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card

namespace OPL168
open Finset
variable {J : Type*} [Fintype J] [DecidableEq J] {n : ℕ}

theorem exists_active_separating
    (R : J → (Fin n → ℚ) →ₗ[ℚ] ℚ) (b : J → ℚ)
    (hc : HasCoordinateRows R b) (hfeas : ∃ y, FeasibleRows R b y) :
    ∃ y, FeasibleRows R b y ∧
      ∀ d : Fin n → ℚ, (∀ j ∈ activeRows R b y, R j d = 0) → d = 0 := by
  classical
  let possible := (Finset.range (Fintype.card J + 1)).filter fun k =>
    ∃ y : Fin n → ℚ, FeasibleRows R b y ∧ (activeRows R b y).card = k
  have cardbound (y : Fin n → ℚ) : (activeRows R b y).card ≤ Fintype.card J := by
    simpa using (Finset.card_le_card (Finset.subset_univ (activeRows R b y)))
  have hpossible : possible.Nonempty := by
    obtain ⟨y,hy⟩ := hfeas
    refine ⟨(activeRows R b y).card,mem_filter.mpr ⟨?_,y,hy,rfl⟩⟩
    exact mem_range.mpr (Nat.lt_succ_of_le (cardbound y))
  let k := possible.max' hpossible
  have hk : k ∈ possible := max'_mem _ _
  obtain ⟨y,hy,hcard⟩ := (mem_filter.mp hk).2
  refine ⟨y,hy,fun d ha => ?_⟩
  by_contra hd
  obtain ⟨e,he,t,ht,hfeas',hsub,j,hjold,hjnew,hjd⟩ :=
    boundary_nonzero hy hc ha hd
  have hins : insert j (activeRows R b y) ⊆ activeRows R b (y+t • e) :=
    by
      intro x hx
      rcases Finset.mem_insert.mp hx with h | h
      · subst x; exact hjnew
      · exact hsub h
  have hle := Finset.card_le_card hins
  rw [Finset.card_insert_of_notMem hjold] at hle
  have hmem : (activeRows R b (y+t • e)).card ∈ possible :=
    mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (cardbound (y+t • e))),
      y+t • e,hfeas',rfl⟩
  have hmax : (activeRows R b (y+t • e)).card ≤ k :=
    le_max' possible _ hmem
  rw [hcard] at hle
  omega

end OPL168
