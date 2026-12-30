/- Candidate incremental use of accepted P032RadicalMatrix: all positive
adjacent stages of the explicit radical-word free coordinate resolution.
Not a DGA or a strictly Koszul presentation proof. -/
import P032RadicalMatrix
import Mathlib.Logic.Equiv.Fin.Basic
namespace P032
open scoped BigOperators
variable (K : Type*) [Field K]

/-- Each column corresponds to a first radical letter and a suffix. -/
def splitCoeff (e q : ℕ) : Coeff K e (e*q) q :=
  fun i j b=>if j=(finProdFinEquiv (b,i) : Fin (e*q)) then 1 else 0

theorem splitReduced_apply (e q : ℕ) (x : Top K (e*q))
    (ij : Fin e × Fin q) :
    reduced K (splitCoeff K e q) x ij = x (finProdFinEquiv ij) := by
  change (∑ j : Fin (e*q),x j*(if j=finProdFinEquiv ij then 1 else 0))=_
  simp [mul_ite]

theorem splitReduced_injective (e q : ℕ) :
    Function.Injective (reduced K (splitCoeff K e q)) := by
  intro a b h
  funext j
  have h' := congrFun h (finProdFinEquiv.symm j)
  simpa only [splitReduced_apply,Equiv.apply_symm_apply] using h'

theorem splitReduced_surjective (e q : ℕ) :
    Function.Surjective (reduced K (splitCoeff K e q)) := by
  intro z
  refine ⟨fun j=>z (finProdFinEquiv.symm j),?_⟩
  funext ij
  rw [splitReduced_apply,Equiv.symm_apply_apply]

/-- Exact in every adjacent positive pair, including e=0 or q=0. This
uses actual matrix transport from the accepted P032 block. -/
theorem splitMatrix_exact (e q : ℕ) :
    ExactMatrix K (splitCoeff K e q) (splitCoeff K e (e*q)) := by
  apply (exactMatrix_iff K _ _).mpr
  intro x
  constructor
  · intro hx
    have hx0 : reduced K (splitCoeff K e q) x.1=0 := congrArg Prod.snd hx
    have ht : x.1=0 := splitReduced_injective K e q (by rw [hx0,map_zero])
    obtain ⟨y,hy⟩ := splitReduced_surjective K e (e*q) x.2
    exact ⟨(y,0),Prod.ext ht.symm hy⟩
  · rintro ⟨y,hy⟩
    have hx : (0:Top K (e*q))=x.1 := congrArg Prod.fst hy
    simp [diff,←hx]

/-- Actual d∘d=0 for the radical-word coordinate maps. -/
theorem splitMatrix_square_zero (e q : ℕ)
    (x : Native K e (e*(e*q))) :
    matrixDiff K (splitCoeff K e q)
      (matrixDiff K (splitCoeff K e (e*q)) x)=0 := by
  exact (splitMatrix_exact K e q _).mpr ⟨x,rfl⟩

/-- The conventional ranks e^n*c are obtained without any assumption on
the augmentation; augmentation exactness for R/(L) is a separate stage. -/
theorem word_rank_step (e c n : ℕ) : e^(n+1)*c=e*(e^n*c) := by
  rw [pow_succ']; exact Nat.mul_assoc _ _ _

#print axioms splitReduced_injective
#print axioms splitReduced_surjective
#print axioms splitMatrix_exact
#print axioms splitMatrix_square_zero
end P032
