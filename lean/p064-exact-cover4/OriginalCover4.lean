import ExactCover4
namespace CubeCover4
open Finset

def RealCube : Set (Fin 4 → ℝ) := {u | ∀ i, u i=0 ∨ u i=1}

abbrev NativePlane := (Fin 4 → ℝ) × ℝ

def NativePlane.valid (p : NativePlane) : Prop := ∃ i, p.1 i≠0

def NativePlane.contains (p : NativePlane) (u : Fin 4 → ℝ) : Prop :=
  (∑ i, p.1 i*u i)=p.2

noncomputable def RealPlane.toNative (p : RealPlane) : NativePlane :=
  (![p.a,p.b,p.c,p.d],p.rhs)

noncomputable def NativePlane.toReal (p : NativePlane) : RealPlane :=
  ⟨p.1 0,p.1 1,p.1 2,p.1 3,p.2⟩

theorem native_valid (p : RealPlane) : p.toNative.valid ↔ p.valid := by
  simp [NativePlane.valid,RealPlane.toNative,RealPlane.valid,Fin.exists_fin_succ,or_assoc]

theorem real_valid_native (p : NativePlane) : p.toReal.valid ↔ p.valid := by
  simp [NativePlane.valid,NativePlane.toReal,RealPlane.valid,Fin.exists_fin_succ,or_assoc]

theorem native_contains (p : RealPlane) (v : Fin 16) :
    p.toNative.contains (realPoint v) ↔ p.eval v=0 := by
  simp [NativePlane.contains,RealPlane.toNative,RealPlane.eval,realPoint,Fin.sum_univ_succ,
    sub_eq_zero,add_assoc]

theorem native_real_contains (p : NativePlane) (v : Fin 16) :
    p.contains (realPoint v) ↔ p.toReal.eval v=0 := by
  simp [NativePlane.contains,NativePlane.toReal,RealPlane.eval,realPoint,Fin.sum_univ_succ,
    sub_eq_zero,add_assoc]

/-- Literal exact-cover semantics on the real cube: outside cube, planes
    impose no condition; the union intersects the cube in precisely S. -/
def OriginalExactCover (S : Set (Fin 4 → ℝ)) (bound : Nat) : Prop :=
  ∃ hs : List NativePlane, hs.length≤bound ∧ (∀ p∈hs, p.valid) ∧
    ∀ u∈RealCube, u∈S ↔ ∃ p∈hs, p.contains u

noncomputable def indexedTarget (S : Set (Fin 4 → ℝ)) : Finset (Fin 16) := by
  classical
  exact Finset.univ.filter (fun v => realPoint v∈S)

theorem indexedTarget_mem (S : Set (Fin 4 → ℝ)) (v : Fin 16) :
    v∈indexedTarget S ↔ realPoint v∈S := by
  classical
  simp [indexedTarget]

theorem cover_semantic_equivalence (S : Set (Fin 4 → ℝ)) (bound : Nat) :
    OriginalExactCover S bound ↔ ExactRealCover (indexedTarget S) bound := by
  constructor
  · rintro ⟨ps,hp,hnz,he⟩
    refine ⟨ps.map NativePlane.toReal,by simpa using hp,?_,?_⟩
    · intro p hp
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
      exact (real_valid_native q).mpr (hnz q hq)
    · intro v
      rw [indexedTarget_mem,he (realPoint v) (realPoint_cube v)]
      simp only [List.mem_map,exists_exists_and_eq_and]
      simp [native_real_contains]
  · rintro ⟨ps,hp,hnz,he⟩
    refine ⟨ps.map RealPlane.toNative,by simpa using hp,?_,?_⟩
    · intro p hp
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
      exact (native_valid q).mpr (hnz q hq)
    · intro u hu
      obtain ⟨v,rfl⟩ := realPoint_surjective_cube u hu
      rw [← indexedTarget_mem,he]
      simp [native_contains]

/-- The exact maximal cover number of subsets of {0,1}^4 over the reals. -/
theorem original_ec4_upper (S : Set (Fin 4 → ℝ)) (hS : S⊆RealCube) :
    OriginalExactCover S 4 :=
  (cover_semantic_equivalence S 4).mpr (cover4_upper _)

theorem missing_singleton_index (u : Fin 4 → ℝ) (hu : u∈RealCube) :
    ∃ v : Fin 16, indexedTarget (RealCube \ {u})=Finset.univ.erase v := by
  obtain ⟨v,rfl⟩ := realPoint_surjective_cube u hu
  refine ⟨v,?_⟩
  ext w
  rw [indexedTarget_mem]
  simp only [Set.mem_diff,Set.mem_singleton_iff,Finset.mem_erase,Finset.mem_univ,and_true]
  constructor
  · intro h h' ; exact h.2 (congrArg realPoint h')
  · intro h ; exact ⟨realPoint_cube w,fun h' => h (realPoint_injective h')⟩

theorem original_missing_singleton_lower (u : Fin 4 → ℝ) (hu : u∈RealCube) :
    ¬ OriginalExactCover (RealCube \ {u}) 3 := by
  obtain ⟨v,hv⟩ := missing_singleton_index u hu
  intro h
  have hh := (cover_semantic_equivalence _ _).mp h
  rw [hv] at hh
  exact no_short_real_cover v hh

theorem original_needs_four_iff (S : Set (Fin 4 → ℝ)) (hS : S⊆RealCube) :
    (¬ OriginalExactCover S 3) ↔ ∃ u∈RealCube, S=RealCube \ {u} := by
  constructor
  · intro h
    have hc : ¬ ExactRealCover (indexedTarget S) 3 :=
      fun hh => h ((cover_semantic_equivalence S 3).mpr hh)
    obtain ⟨v,hv⟩ := (needs_four_iff_missing_singleton _).mp hc
    refine ⟨realPoint v,realPoint_cube v,?_⟩
    ext u
    by_cases hu : u∈RealCube
    · obtain ⟨w,rfl⟩ := realPoint_surjective_cube u hu
      rw [← indexedTarget_mem,hv]
      simp only [Finset.mem_erase,Finset.mem_univ,and_true,Set.mem_diff,Set.mem_singleton_iff]
      exact ⟨fun h => ⟨realPoint_cube w,fun he => h (realPoint_injective he)⟩,
        fun h he => h.2 (congrArg realPoint he)⟩
    · exact ⟨fun h => False.elim (hu (hS h)),fun h => False.elim (hu h.1)⟩
  · rintro ⟨u,hu,rfl⟩
    exact original_missing_singleton_lower u hu

theorem original_ec4_exact :
    (∀ S⊆RealCube, OriginalExactCover S 4) ∧
    (∀ u∈RealCube, ¬ OriginalExactCover (RealCube \ {u}) 3) :=
  ⟨original_ec4_upper,original_missing_singleton_lower⟩

#print axioms cover_semantic_equivalence
#print axioms original_needs_four_iff
#print axioms original_ec4_exact
end CubeCover4


