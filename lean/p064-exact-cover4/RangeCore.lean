import CoverTable
namespace CubeCover4

def CoveredRange (lo hi : Nat) : Prop :=
  ∀ m, lo≤m → m<hi → ExactCover m (if nearFull m then 4 else 3)

theorem certifiedRange (lo hi : Nat) (rows : List (List Nat))
    (h : checkRange actualTable lo rows = true) (hlen : lo+rows.length=hi) :
    CoveredRange lo hi := by
  intro m hlo hhi
  have hj : m-lo<rows.length := by omega
  have hh := range_sound actualTable actualTable_good lo rows h (m-lo) hj
  rw [show lo+(m-lo)=m by omega] at hh
  exact hh

theorem joinRange {lo mid hi : Nat} (l : CoveredRange lo mid) (r : CoveredRange mid hi) :
    CoveredRange lo hi := by
  intro m hlo hhi
  by_cases hm : m<mid
  · exact l m hlo hm
  · exact r m (by omega) hhi

#print axioms certifiedRange
#print axioms joinRange
end CubeCover4

