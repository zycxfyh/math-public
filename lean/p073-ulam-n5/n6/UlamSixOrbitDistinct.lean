import UlamSixOrbitCover
namespace UlamSix
open scoped BigOperators
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def score (F : Finset (Equiv.Perm (Fin 6))) (x : Fin 6) : Nat :=
  ∑ p ∈ F, (p x).val
def scoreSet (F : Finset (Equiv.Perm (Fin 6))) : Finset Nat :=
  Finset.univ.image (score F)

theorem score_relabel (F : Finset (Equiv.Perm (Fin 6))) (r : Equiv.Perm (Fin 6))
    (x : Fin 6) :
    score (F.map (Relabel r).toEmbedding) x = score F (r.symm x) := by
  simp [score,Finset.sum_map,Relabel]

theorem score_invariant (F : Finset (Equiv.Perm (Fin 6))) (r : Equiv.Perm (Fin 6)) :
    scoreSet (F.map (Relabel r).toEmbedding) = scoreSet F := by
  apply Finset.ext
  intro n
  simp only [scoreSet,Finset.mem_image,Finset.mem_univ,true_and,score_relabel]
  constructor
  · rintro ⟨x,hx⟩
    exact ⟨r.symm x,hx⟩
  · rintro ⟨x,hx⟩
    exact ⟨r x,by simpa using hx⟩

def indexScores (k : Fin 4) : Finset Nat :=
  Finset.univ.image fun x : Fin 6 =>
    ∑ a ∈ (catAt (representativeIndex k)).toFinset, (pos6 a x).val
theorem scores_distinct : ∀ k l : Fin 4, indexScores k = indexScores l → k = l := by decide

theorem scores_native (k : Fin 4) : scoreSet (representative k) = indexScores k := by
  unfold scoreSet indexScores
  congr 1
  funext x
  simp [score,representative,nativeRow,Finset.sum_map]
  rfl

theorem representatives_inequivalent (k l : Fin 4) (h : RelabelEq (representative k) (representative l)) : k = l := by
  obtain ⟨r,hr⟩ := h
  apply scores_distinct k l
  rw [← scores_native,← scores_native,← hr,score_invariant]

theorem representatives_valid (k : Fin 4) :
    (representative k).card = 24 ∧ Anticode (representative k) ∧
      ¬ InCylinder (representative k) ∧ ¬ InRadiusOne (representative k) :=
  native_row_valid (representativeIndex k)

theorem original_four_exact_orbits (F : Finset (Equiv.Perm (Fin 6)))
    (hcard : F.card = 24) (hF : Anticode F) (hn : ¬ InCylinder F) (hb : ¬ InRadiusOne F) :
    ∃! k : Fin 4, RelabelEq (representative k) F := by
  obtain ⟨k,hk⟩ := four_orbit_cover F hcard hF hn hb
  refine ⟨k,hk,?_⟩
  intro l hl
  exact representatives_inequivalent l k (relabel_trans hl (relabel_symm hk))
end UlamSix


