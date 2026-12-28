/- P029: actual fixed-R isomorphism versus left/right marked action.
   Uncompiled candidate.  The carrier tag retains each action's native
   Module instance; no change of the H-coordinate (ring automorphism)
   is allowed in FixedIso. -/
import SplitThreeActualCases
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
set_option autoImplicit false
namespace P029.FixedRingIso
open P029.NativeCriterion P029.SplitRing
variable {k : Type*} [Field k] {u : Nat}

/-- Phantom tag prevents conflating distinct native R-action instances. -/
def Rep (rho : H k →ₗ[k] Rect k u) := V k u
instance repAdd (rho : H k →ₗ[k] Rect k u) : AddCommGroup (Rep rho) :=
  inferInstanceAs (AddCommGroup (V k u))
instance repModule (rho : H k →ₗ[k] Rect k u) : Module (R k) (Rep rho) :=
  actionModule rho

abbrev Mark (k : Type*) [Field k] (u : Nat) := H k →ₗ[k] Rect k u

def FixedIso (rho sigma : Mark k u) : Prop :=
  Nonempty (Rep rho ≃ₗ[R k] Rep sigma)

def MarkedEquivalent (rho sigma : Mark k u) : Prop :=
  ∃ P : Matrix (Fin u) (Fin u) k, ∃ Q : Matrix (Fin 2) (Fin 2) k,
    IsUnit P ∧ IsUnit Q ∧ ∀ h : H k,Q*(rho h)=(sigma h)*P

def Intertwines (rho sigma : Mark k u) (F : V k u → V k u) : Prop :=
  ∀ r : R k,∀ z : V k u,F (actionAlg rho r z)=actionAlg sigma r (F z)

theorem inl_eval (rho : Mark k u) (a : k) (z : V k u) :
    actionAlg rho (TrivSqZeroExt.inl a) z=a • z := by
  rw [actionAlg_apply]
  simp
  rfl

theorem inr_eval (rho : Mark k u) (h : H k) (z : V k u) :
    actionAlg rho (TrivSqZeroExt.inr h) z=(0,(rho h).mulVec z.1) := by
  rw [actionAlg_apply]
  simp

/-- Genuine native R-linear isomorphism is exactly an invertible k-linear
    map commuting with the actions of the SAME ring element. -/
theorem fixedIso_iff_intertwiner (rho sigma : Mark k u) :
    FixedIso rho sigma ↔ ∃ F : V k u ≃ₗ[k] V k u, Intertwines rho sigma F := by
  constructor
  · rintro ⟨f⟩
    let F : V k u ≃ₗ[k] V k u :=
      { toFun := f
        invFun := f.symm
        left_inv := f.left_inv
        right_inv := f.right_inv
        map_add' := f.map_add
        map_smul' := fun a z=>by
          change (show V k u from f (a • z))=a • (show V k u from f z)
          rw [← inl_eval rho a z,← inl_eval sigma a (f z)]
          exact f.map_smul (TrivSqZeroExt.inl a : R k) z }
    exact ⟨F,fun r z=>f.map_smul r z⟩
  · rintro ⟨F,hF⟩
    exact ⟨{
      toFun := F
      invFun := F.symm
      left_inv := F.left_inv
      right_inv := F.right_inv
      map_add' := F.map_add
      map_smul' := fun r z=>hF r z }⟩

theorem intertwiner_preserves_radical (rho sigma : Mark k u)
    (hL : ∀ w : W k,w ≠ 0 → LineRealized (Set.range rho) w)
    (F : V k u ≃ₗ[k] V k u) (hF : Intertwines rho sigma F) :
    ∀ w : W k,(F (0,w)).1=0 := by
  classical
  intro w
  by_cases h:w=0
  · subst w
    change (F 0).1=0
    rw [map_zero]
    rfl
  obtain ⟨m,⟨a,rfl⟩,⟨x,hx⟩,_⟩ := hL w h
  have hw : actionAlg rho (TrivSqZeroExt.inr a) ((x,0):V k u)=(0,w) := by
    rw [inr_eval,hx]
  rw [← hw,hF,inr_eval]

theorem inverse_intertwines (rho sigma : Mark k u)
    (F : V k u ≃ₗ[k] V k u) (hF : Intertwines rho sigma F) :
    Intertwines sigma rho F.symm := by
  intro r z
  apply F.injective
  rw [LinearEquiv.apply_symm_apply,hF,LinearEquiv.apply_symm_apply]

/-- Extract the blocks from the actual k-linear isomorphism, then prove
    P,Q invertible using preservation of the radical by both directions. -/
theorem intertwiner_to_marked_pair (rho sigma : Mark k u)
    (hLr : ∀ w : W k,w≠0 → LineRealized (Set.range rho) w)
    (hLs : ∀ w : W k,w≠0 → LineRealized (Set.range sigma) w)
    (F : V k u ≃ₗ[k] V k u) (hF : Intertwines rho sigma F) :
    MarkedEquivalent rho sigma := by
  classical
  let G := F.toLinearMap
  let P : Matrix (Fin u) (Fin u) k :=
    LinearMap.toMatrix' ((LinearMap.fst k (U k u) (W k)).comp
      (G.comp (LinearMap.inl k (U k u) (W k))))
  let C : Rect k u :=
    LinearMap.toMatrix' ((LinearMap.snd k (U k u) (W k)).comp
      (G.comp (LinearMap.inl k (U k u) (W k))))
  let Q : Matrix (Fin 2) (Fin 2) k :=
    LinearMap.toMatrix' ((LinearMap.snd k (U k u) (W k)).comp
      (G.comp (LinearMap.inr k (U k u) (W k))))
  have hP : ∀ x : U k u,P.mulVec x=(F (x,0)).1 := by
    intro x
    dsimp only [P]
    rw [LinearMap.toMatrix'_mulVec]
    rfl
  have hC : ∀ x : U k u,C.mulVec x=(F (x,0)).2 := by
    intro x
    dsimp only [C]
    rw [LinearMap.toMatrix'_mulVec]
    rfl
  have hQ : ∀ w : W k,Q.mulVec w=(F (0,w)).2 := by
    intro w
    dsimp only [Q]
    rw [LinearMap.toMatrix'_mulVec]
    rfl
  have hrad := intertwiner_preserves_radical rho sigma hLr F hF
  have hradInv := intertwiner_preserves_radical sigma rho hLs F.symm
    (inverse_intertwines rho sigma F hF)
  have hexp : ∀ z : V k u,F z=(P.mulVec z.1,C.mulVec z.1+Q.mulVec z.2) := by
    intro z
    have he : (z.1,0)+(0,z.2)=z := by apply Prod.ext <;> simp
    calc
      F z=F (z.1,0)+F (0,z.2) := by rw [← F.map_add,he]
      _ = _ := by
        rw [hP,hC,hQ]
        apply Prod.ext
        · change (F (z.1,0)).1+(F (0,z.2)).1=(F (z.1,0)).1
          rw [hrad,add_zero]
        · rfl
  have hPu : IsUnit P := by
    apply Matrix.mulVec_injective_iff_isUnit.mp
    intro x y hxy
    apply sub_eq_zero.mp
    have hz : P.mulVec (x-y)=0 := by rw [Matrix.mulVec_sub,hxy,sub_self]
    have he : F ((x-y),0)=(0,C.mulVec (x-y)) := by
      rw [hexp,hz,Matrix.mulVec_zero,add_zero]
    have h := hradInv (C.mulVec (x-y))
    rw [← he,LinearEquiv.symm_apply_apply] at h
    exact h
  have hQu : IsUnit Q := by
    apply Matrix.mulVec_injective_iff_isUnit.mp
    intro x y hxy
    have he : F (0,x)=F (0,y) := by
      rw [hexp,hexp,Matrix.mulVec_zero,Matrix.mulVec_zero,zero_add,zero_add,hxy]
    exact congrArg Prod.snd (F.injective he)
  refine ⟨P,Q,hPu,hQu,?_⟩
  intro a
  ext i j
  let x : U k u := Pi.single j 1
  have h := hF (TrivSqZeroExt.inr a) ((x,0):V k u)
  rw [inr_eval,inr_eval,hexp (0,(rho a).mulVec x),hexp (x,0)] at h
  have h' := congrArg Prod.snd h
  change C.mulVec 0+Q.mulVec ((rho a).mulVec x)=(sigma a).mulVec (P.mulVec x) at h'
  rw [Matrix.mulVec_zero,zero_add,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec] at h'
  dsimp only [x] at h'
  rw [Matrix.mulVec_single_one,Matrix.mulVec_single_one] at h'
  exact congrFun h' i

theorem marked_pair_to_intertwiner (rho sigma : Mark k u)
    (he : MarkedEquivalent rho sigma) :
    ∃ F : V k u ≃ₗ[k] V k u, Intertwines rho sigma F := by
  classical
  obtain ⟨P,Q,hP,hQ,hc⟩ := he
  let G : Module.End k (V k u) :=
    { toFun := fun z=>(P.mulVec z.1,Q.mulVec z.2)
      map_add' := by intro x y; apply Prod.ext <;> simp [Matrix.mulVec_add]
      map_smul' := by intro r z; apply Prod.ext <;> simp [Matrix.mulVec_smul] }
  have hPi := Matrix.mulVec_injective_iff_isUnit.mpr hP
  have hQi := Matrix.mulVec_injective_iff_isUnit.mpr hQ
  have hPs := Matrix.mulVec_surjective_iff_isUnit.mpr hP
  have hQs := Matrix.mulVec_surjective_iff_isUnit.mpr hQ
  have hGi : Function.Injective G := by
    intro x y h
    exact Prod.ext (hPi (congrArg Prod.fst h)) (hQi (congrArg Prod.snd h))
  have hGs : Function.Surjective G := by
    intro z
    obtain ⟨x,hx⟩ := hPs z.1
    obtain ⟨y,hy⟩ := hQs z.2
    exact ⟨(x,y),Prod.ext hx hy⟩
  let F := LinearEquiv.ofBijective G ⟨hGi,hGs⟩
  have hF : ∀ z : V k u,F z=(P.mulVec z.1,Q.mulVec z.2) := fun _=>rfl
  refine ⟨F,?_⟩
  intro r z
  rw [actionAlg_apply,actionAlg_apply,hF,hF]
  apply Prod.ext
  · change P.mulVec (r.fst • z.1)=r.fst • P.mulVec z.1
    rw [Matrix.mulVec_smul]
  · change Q.mulVec (r.fst • z.2+(rho r.snd).mulVec z.1)=
      r.fst • Q.mulVec z.2+(sigma r.snd).mulVec (P.mulVec z.1)
    rw [Matrix.mulVec_add,Matrix.mulVec_smul,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,hc]

/-- Exact fixed-ring equivalence for the represented (u,2) modules.
    The quantifier h is unchanged, so this does not quotient GL(H). -/
theorem fixed_module_iso_iff_marked_equiv (rho sigma : Mark k u)
    (hLr : ∀ w : W k,w≠0 → LineRealized (Set.range rho) w)
    (hLs : ∀ w : W k,w≠0 → LineRealized (Set.range sigma) w) :
    FixedIso rho sigma ↔ MarkedEquivalent rho sigma := by
  rw [fixedIso_iff_intertwiner]
  exact ⟨fun ⟨F,hF⟩=>intertwiner_to_marked_pair rho sigma hLr hLs F hF,
    marked_pair_to_intertwiner rho sigma⟩

#print axioms fixedIso_iff_intertwiner
#print axioms intertwiner_to_marked_pair
#print axioms marked_pair_to_intertwiner
#print axioms fixed_module_iso_iff_marked_equiv
end P029.FixedRingIso
