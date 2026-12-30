/- Candidate real surjective square-zero quotient and explicit free-coordinate
augmentation. Depends only on the exact matrix and radical-word rank blocks. -/
import P032RadicalResolution
namespace P032
open scoped BigOperators
variable (K : Type*) [Field K]

/-- Forget the first c radical coordinates, retaining the scalar and last t. -/
def radicalProject (c t : ℕ) : R K (c+t) →+* R K t where
  toFun x := (x.fst,fun i=>x.snd (Fin.natAdd c i))
  map_zero' := rfl
  map_one' := rfl
  map_add' x y := rfl
  map_mul' x y := rfl

theorem radicalProject_surjective (c t : ℕ) :
    Function.Surjective (radicalProject K c t) := by
  intro x
  refine ⟨(x.fst,Fin.addCases (fun _=>0) x.snd),?_⟩
  apply TrivSqZeroExt.ext
  · rfl
  · funext i
    change Fin.addCases (fun _ : Fin c => (0:K)) x.snd (Fin.natAdd c i)=x.snd i
    simp

/-- A_1 has c generators for the ideal of discarded radical coordinates. -/
def augmentCoeff (c t : ℕ) : Coeff K (c+t) c 1 :=
  fun _ j b=>Fin.addCases (fun i=>if i=j then 1 else 0) (fun _=>0) b

theorem augmentReduced_left (c t : ℕ) (x : Top K c) (i : Fin c) (j : Fin 1) :
    reduced K (augmentCoeff K c t) x (Fin.castAdd t i,j)=x i := by
  change (∑ k : Fin c,x k*Fin.addCases
    (fun i'=>if i'=k then 1 else 0) (fun _ : Fin t=>0) (Fin.castAdd t i))=_
  simp [mul_ite]

theorem augmentReduced_right (c t : ℕ) (x : Top K c) (i : Fin t) (j : Fin 1) :
    reduced K (augmentCoeff K c t) x (Fin.natAdd c i,j)=0 := by
  change (∑ k : Fin c,x k*Fin.addCases
    (fun i'=>if i'=k then 1 else 0) (fun _ : Fin t=>0) (Fin.natAdd c i))=_
  simp

theorem augmentReduced_injective (c t : ℕ) :
    Function.Injective (reduced K (augmentCoeff K c t)) := by
  intro a b h
  funext i
  have h' := congrFun h (Fin.castAdd t i,0)
  simpa only [augmentReduced_left] using h'

/-- Exact augmentation A_0=R^1 → S=R_t: image of the actual radical-entry
matrix equals the kernel of the actual ring hom evaluated at 0. -/
theorem augmentation_exact (c t : ℕ) (x : Native K (c+t) 1) :
    radicalProject K c t (x 0)=0 ↔
      ∃ y : Native K (c+t) c,matrixDiff K (augmentCoeff K c t) y=x := by
  constructor
  · intro hx
    have hx0 : (x 0).fst=0 := congrArg TrivSqZeroExt.fst hx
    have hxR : ∀ i : Fin t,(x 0).snd (Fin.natAdd c i)=0 :=
      fun i=>congrFun (congrArg TrivSqZeroExt.snd hx) i
    let y : Native K (c+t) c := fun i=>TrivSqZeroExt.inl ((x 0).snd (Fin.castAdd t i))
    refine ⟨y,?_⟩
    apply toSlice_injective K
    rw [matrixDiff_toSlice]
    apply Prod.ext
    · funext j
      have hj : j=0 := Subsingleton.elim _ _
      simpa [diff,toSlice,hj] using hx0.symm
    · funext ij
      rcases ij with ⟨i,j⟩
      have hj : j=0 := Subsingleton.elim _ _
      change reduced K (augmentCoeff K c t) (toSlice K y).1 (i,j)=(x j).snd i
      rw [hj]
      refine Fin.addCases ?_ ?_ i
      · intro b
        rw [augmentReduced_left]
        rfl
      · intro b
        rw [augmentReduced_right,hxR b]
  · rintro ⟨y,hy⟩
    have ht := congrArg (toSlice K) hy
    rw [matrixDiff_toSlice] at ht
    have h0 : (x 0).fst=0 := (congrFun (congrArg Prod.fst ht) 0).symm
    have hR (i : Fin t) : (x 0).snd (Fin.natAdd c i)=0 := by
      have h := congrFun (congrArg Prod.snd ht) (Fin.natAdd c i,0)
      change reduced K (augmentCoeff K c t) (toSlice K y).1 (Fin.natAdd c i,0)=_ at h
      rw [augmentReduced_right] at h
      exact h.symm
    apply TrivSqZeroExt.ext
    · exact h0
    · funext i
      exact hR i

theorem exact_first_positive (c t : ℕ) :
    ExactMatrix K (augmentCoeff K c t) (splitCoeff K (c+t) c) := by
  apply (exactMatrix_iff K _ _).mpr
  intro x
  constructor
  · intro hx
    have hz : reduced K (augmentCoeff K c t) x.1=0 := congrArg Prod.snd hx
    have ht : x.1=0 := augmentReduced_injective K c t (by rw [hz,map_zero])
    obtain ⟨y,hy⟩ := splitReduced_surjective K (c+t) c x.2
    exact ⟨(y,0),Prod.ext ht.symm hy⟩
  · rintro ⟨y,hy⟩
    have ht : (0:Top K c)=x.1 := congrArg Prod.fst hy
    simp [diff,←ht]

#print axioms radicalProject_surjective
#print axioms augmentReduced_injective
#print axioms augmentation_exact
#print axioms exact_first_positive
end P032
