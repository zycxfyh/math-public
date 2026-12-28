/- Original module endomorphisms have exactly the indicated diagonal scalar
   blocks under the native image-line coverage and common-kernel conditions.
   This does not yet count marked action-space isomorphism classes. -/
import SplitThreeRingModule
set_option autoImplicit false
namespace P029.EndomorphismBridge
open P029.NativeCriterion P029.SplitRing
variable {k : Type*} [Field k] {u : Nat}

def underlying (rho : H k →ₗ[k] Rect k u)
    (f : letI := actionModule rho; Module.End (R k) (V k u)) :
    Module.End k (V k u) := by
  letI := actionModule rho
  exact
    { toFun := f
      map_add' := f.map_add
      map_smul' := fun r z=> by
        change f (r • z)=r • f z
        rw [← scalar_action rho r z,f.map_smul,scalar_action] }

theorem preserves_radical (rho : H k →ₗ[k] Rect k u)
    (hL : ∀ w : W k, w ≠ 0 → LineRealized (Set.range rho) w) :
    letI := actionModule rho
    ∀ f : Module.End (R k) (V k u), ∀ w : W k, (f (0,w)).1=0 := by
  classical
  letI := actionModule rho
  intro f w
  by_cases hz:w=0
  · subst w
    change (f 0).1=0
    rw [map_zero]
    rfl
  obtain ⟨h,⟨a,rfl⟩,⟨x,hx⟩,_⟩ := hL w hz
  have hw : (TrivSqZeroExt.inr a : R k) • ((x,0):V k u)=(0,w) := by
    rw [radical_action,hx]
  rw [← hw,f.map_smul,radical_action]

theorem actual_endomorphism_diagonal (rho : H k →ₗ[k] Rect k u)
    (hL : ∀ w : W k, w ≠ 0 → LineRealized (Set.range rho) w)
    (hK : CommonKernelZero (Set.range rho)) :
    letI := actionModule rho
    ∀ f : Module.End (R k) (V k u), ∃ t : k, ∃ C : Rect k u,
      ∀ z : V k u, f z=(t • z.1,C.mulVec z.1+t • z.2) := by
  classical
  letI := actionModule rho
  intro f
  let F := underlying rho f
  let A : Matrix (Fin u) (Fin u) k :=
    LinearMap.toMatrix' ((LinearMap.fst k (U k u) (W k)).comp
      (F.comp (LinearMap.inl k (U k u) (W k))))
  let C : Rect k u :=
    LinearMap.toMatrix' ((LinearMap.snd k (U k u) (W k)).comp
      (F.comp (LinearMap.inl k (U k u) (W k))))
  let D : Matrix (Fin 2) (Fin 2) k :=
    LinearMap.toMatrix' ((LinearMap.snd k (U k u) (W k)).comp
      (F.comp (LinearMap.inr k (U k u) (W k))))
  have hA : ∀ x : U k u,A.mulVec x=(f (x,0)).1 := by
    intro x
    dsimp only [A]
    rw [LinearMap.toMatrix'_mulVec]
    rfl
  have hC : ∀ x : U k u,C.mulVec x=(f (x,0)).2 := by
    intro x
    dsimp only [C]
    rw [LinearMap.toMatrix'_mulVec]
    rfl
  have hD : ∀ w : W k,D.mulVec w=(f (0,w)).2 := by
    intro w
    dsimp only [D]
    rw [LinearMap.toMatrix'_mulVec]
    rfl
  have hf : ∀ z : V k u, f z=(A.mulVec z.1,C.mulVec z.1+D.mulVec z.2) := by
    intro z
    have he : (z.1,0)+(0,z.2)=z := by apply Prod.ext <;> simp
    calc
      f z=f (z.1,0)+f (0,z.2) := by rw [← f.map_add,he]
      _ = _ := by
        rw [hA,hC,hD]
        apply Prod.ext
        · change (f (z.1,0)).1+(f (0,z.2)).1=(f (z.1,0)).1
          rw [preserves_radical rho hL f,add_zero]
        · rfl
  have hc : Compatible (Set.range rho) A D := by
    rintro h ⟨a,rfl⟩
    ext i j
    let x : U k u := Pi.single j 1
    have h := f.map_smul (TrivSqZeroExt.inr a : R k) ((x,0):V k u)
    rw [radical_action,radical_action,hf (0,(rho a).mulVec x),hf (x,0)] at h
    have h' := congrArg Prod.snd h
    change C.mulVec 0+D.mulVec ((rho a).mulVec x)=(rho a).mulVec (A.mulVec x) at h'
    rw [Matrix.mulVec_zero,zero_add,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec] at h'
    dsimp only [x] at h'
    rw [Matrix.mulVec_single_one,Matrix.mulVec_single_one] at h'
    exact congrFun h' i
  obtain ⟨t,htA,htD⟩ := compatible_is_same_scalar hL hK A D hc
  refine ⟨t,C,?_⟩
  intro z
  rw [hf,htA,htD,Matrix.smul_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,Matrix.one_mulVec]

#print axioms preserves_radical
#print axioms actual_endomorphism_diagonal
end P029.EndomorphismBridge
