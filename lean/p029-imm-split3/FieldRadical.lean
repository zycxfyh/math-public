/- Distinguish the models by linear dimension, including over infinite fields. -/
import SplitThreeOriginalFinal
set_option autoImplicit false
namespace P029.ArbitraryField
open P029.SplitRing P029.NativeCriterion P029.FixedRingIso P029.MarkingOrbits
open P029.ThreeTwoClassification P029.OriginalBridge P029.AbstractRepresentation
open P029.DimensionMiddle P029.MiddleCoordinates P029.ExtremeCatalog
open P029.DualAcceptance P029.ActualIMM P029.GenericNecessity
universe u
variable {K : Type u} [Field K]

/-- Coordinates for the set of individual radical products. In these
    modules that set is already a subspace. -/
structure Output (K : Type*) [Field K] (M E : Type*) [AddCommGroup M] [Module (R K) M]
    [AddCommGroup E] [Module K E] where
  put : E → M
  read : M → E
  retract : ∀ w, read (put w) = w
  add : ∀ a b, put (a + b) = put a + put b
  scale : ∀ (a : K) b, put (a • b) = (TrivSqZeroExt.inl a : R K) • put b
  hit : ∀ w, ∃ h : H K, ∃ x : M, (TrivSqZeroExt.inr h : R K) • x = put w
  cover : ∀ (h : H K) (x : M), put (read ((TrivSqZeroExt.inr h : R K) • x)) =
    (TrivSqZeroExt.inr h : R K) • x

section
variable {M N E F : Type*} [AddCommGroup M] [Module (R K) M]
  [AddCommGroup N] [Module (R K) N] [AddCommGroup E] [Module K E] [AddCommGroup F] [Module K F]
variable (a : Output K M E) (b : Output K N F) (e : M ≃ₗ[R K] N)

theorem onOutput (x : E) : b.put (b.read (e (a.put x))) = e (a.put x) := by
  obtain ⟨h,y,hy⟩ := a.hit x
  rw [← hy,map_smul,b.cover]

def outputEquiv : E ≃ₗ[K] F where
  toFun x := b.read (e (a.put x))
  invFun y := a.read (e.symm (b.put y))
  left_inv x := by
    change a.read (e.symm (b.put (b.read (e (a.put x))))) = x
    rw [onOutput a b e,e.symm_apply_apply,a.retract]
  right_inv y := by
    change b.read (e (a.put (a.read (e.symm (b.put y))))) = y
    rw [onOutput b a e.symm,e.apply_symm_apply,b.retract]
  map_add' x y := by
    apply (Function.LeftInverse.injective b.retract)
    rw [b.add,onOutput a b e,onOutput a b e,onOutput a b e,a.add,map_add]
  map_smul' r x := by
    apply (Function.LeftInverse.injective b.retract)
    change b.put (b.read (e (a.put (r • x)))) = b.put (r • b.read (e (a.put x)))
    rw [b.scale,onOutput a b e,onOutput a b e,a.scale,map_smul]

end

def regularOutput : Output K (R K) (H K) where
  put := TrivSqZeroExt.inr
  read := TrivSqZeroExt.snd
  retract _ := rfl
  add _ _ := TrivSqZeroExt.inr_add K _ _
  scale a b := by
    change _ = (TrivSqZeroExt.inl a : R K) * TrivSqZeroExt.inr b
    ext <;> simp
  hit w := ⟨w,1,by simp⟩
  cover h x := by
    change TrivSqZeroExt.inr ((TrivSqZeroExt.inr h : R K) * x).snd =
      (TrivSqZeroExt.inr h : R K) * x
    exact TrivSqZeroExt.ext (by simp) rfl

def middleOutput {n : ℕ} (m : GoodMarks K n) : Output K (Rep m.val) (W K) := by
  letI := actionModule m.val
  change Output K (V K n) (W K)
  exact {
    put := fun w => (0,w)
    read := Prod.snd
    retract := fun _ => rfl
    add := by intros; simp
    scale := by intro a b; rw [scalar_action]; simp
    hit := by
      intro w
      by_cases hw : w = 0
      · exact ⟨0,0,by rw [hw]; exact zero_smul (R K) (0 : V K n)⟩
      · obtain ⟨h,⟨a,rfl⟩,⟨x,hx⟩,_⟩ := m.property.2.1 w hw
        exact ⟨a,(x,0),by rw [radical_action,hx]⟩
    cover := by intro h x; rw [radical_action] }

def dualOutput : Output K (DualRep K) K := by
  letI := nativeAction (dualMark : Marking K (DualTop K) K)
  change Output K (DualTop K × K) K
  exact {
    put := fun w => (0,w)
    read := Prod.snd
    retract := fun _ => rfl
    add := by intros; simp
    scale := by intro a b; rw [scalar_inl]; simp [smul_eq_mul]
    hit := fun w => ⟨h0,(w • x0,0),dual_radical_image w⟩
    cover := by
      intro h x
      rw [generalAction]
      apply Prod.ext
      · change (0 : DualTop K) = (0 : K) • x.1
        rw [zero_smul]
      · rfl }

theorem noRegularDual (e : R K ≃ₗ[R K] DualRep K) : False := by
  have h := (outputEquiv regularOutput dualOutput e).finrank_eq
  simp [H] at h

theorem noRegularMiddle {n : ℕ} (m : GoodMarks K n)
    (e : R K ≃ₗ[R K] Rep m.val) : False := by
  have h := (outputEquiv regularOutput (middleOutput m) e).finrank_eq
  simp [H,W] at h

theorem noMiddleDual {n : ℕ} (m : GoodMarks K n)
    (e : Rep m.val ≃ₗ[R K] DualRep K) : False := by
  have h := (outputEquiv (middleOutput m) dualOutput e).finrank_eq
  simp [W] at h

theorem noMixedSize (m : GoodMarks K 2) (n : GoodMarks K 3)
    (e : Rep m.val ≃ₗ[R K] Rep n.val) : False := by
  let f : V K 2 ≃ₗ[K] V K 3 := {
    toFun := e
    invFun := e.symm
    left_inv := e.symm_apply_apply
    right_inv := e.apply_symm_apply
    map_add' := fun _ _ => e.map_add _ _
    map_smul' := by
      intro a x
      have h := e.map_smul (TrivSqZeroExt.inl a : R K) x
      change e (actionAlg m.val (TrivSqZeroExt.inl a) x) =
        actionAlg n.val (TrivSqZeroExt.inl a) (e x) at h
      exact (congrArg (fun z : V K 2 => e z) (inl_eval m.val a x).symm).trans
        (h.trans (inl_eval n.val a (e x))) }
  have h := f.finrank_eq
  simp [V,U,W,Module.finrank_prod] at h

#print axioms noRegularDual
#print axioms noRegularMiddle
#print axioms noMiddleDual
#print axioms noMixedSize
end P029.ArbitraryField
