/- Classification for every field, fixing the radical labels.
   This extends the binary catalogue without changing its definitions. -/
import FieldRadical
import FieldMiddle
set_option autoImplicit false
namespace P029.ArbitraryField
open P029.SplitRing P029.NativeCriterion P029.FixedRingIso P029.MarkingOrbits
open P029.ThreeTwoClassification P029.OriginalBridge P029.AbstractRepresentation
open P029.DimensionMiddle P029.MiddleCoordinates P029.ExtremeCatalog
open P029.DualAcceptance P029.ActualIMM P029.GenericNecessity
universe u
variable {K : Type u} [Field K]

open P029.FieldExtension

abbrev Index (K : Type*) [Field K] :=
  Unit ⊕ (GoodClasses K 2 ⊕ (GoodClasses K 3 ⊕ Unit))

noncomputable def Model : Index K → Type u
  | .inl _ => R K
  | .inr (.inl a) => Rep a.out.val
  | .inr (.inr (.inl b)) => Rep b.out.val
  | .inr (.inr (.inr _)) => DualRep K

noncomputable instance modelAdd (i : Index K) : AddCommGroup (Model i) := by
  rcases i with a|(b|(c|d)) <;> unfold Model <;> infer_instance

noncomputable instance modelModule (i : Index K) : Module (R K) (Model i) := by
  rcases i with a|(b|(c|d)) <;> unfold Model <;> infer_instance

theorem middle_index_eq {u:Nat}(a b:GoodClasses K u)
    (h:Nonempty (Rep a.out.val≃ₗ[R K] Rep b.out.val)):a=b:=by
  have he:Quotient.mk (goodSetoid K u) a.out=Quotient.mk (goodSetoid K u) b.out:=
    Quotient.sound h
  simpa only [Quotient.out_eq] using he

theorem model_unique (i j : Index K) :
    Nonempty (Model i ≃ₗ[R K] Model j) → i = j := by
  rintro ⟨e⟩
  rcases i with a|(b|(c|d)) <;> rcases j with a'|(b'|(c'|d'))
  · cases a; cases a'; rfl
  · exact (noRegularMiddle b'.out e).elim
  · exact (noRegularMiddle c'.out e).elim
  · exact (noRegularDual (K:=K) e).elim
  · exact (noRegularMiddle b.out e.symm).elim
  · exact congrArg Sum.inr (congrArg Sum.inl (middle_index_eq b b' ⟨e⟩))
  · exact (noMixedSize b.out c'.out e).elim
  · exact (noMiddleDual b.out e).elim
  · exact (noRegularMiddle c.out e.symm).elim
  · exact (noMixedSize b'.out c.out e.symm).elim
  · exact congrArg Sum.inr (congrArg Sum.inr (congrArg Sum.inl (middle_index_eq c c' ⟨e⟩)))
  · exact (noMiddleDual c.out e).elim
  · exact (noRegularDual (K:=K) e.symm).elim
  · exact (noMiddleDual b'.out e.symm).elim
  · exact (noMiddleDual c'.out e.symm).elim
  · cases d; cases d'; rfl

theorem middle_accepted {u:Nat}(m:GoodMarks K u)(hu:0<u):
    FaithfulSMul (R K) (Rep m.val) ∧ IsIMM (R K) (Rep m.val):=
  faithful_IMM_realization m.val m.property.1 hu m.property.2.1 m.property.2.2

theorem every_model_accepted (i:Index K):
    FaithfulSMul (R K) (Model i) ∧ IsIMM (R K) (Model i):=by
  rcases i with a|(b|(c|d))
  · exact ⟨inferInstanceAs (FaithfulSMul (R K) (R K)),regularIMM⟩
  · exact middle_accepted b.out (by decide)
  · exact middle_accepted c.out (by decide)
  · exact ⟨dual_faithful,dualIMM⟩

theorem ringFinite : Module.Finite K (R K) := by
  let f : K × H K →ₗ[K] R K := {
    toFun := fun z => ⟨z.1,z.2⟩
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }
  exact Module.Finite.of_surjective f (fun r => ⟨(r.fst,r.snd),TrivSqZeroExt.ext rfl rfl⟩)

theorem finiteOverRing (M : Type*) [AddCommGroup M] [Module K M] [Module (R K) M]
    [Module.Finite K M] (h : ∀ a : K, ∀ x : M, (TrivSqZeroExt.inl a : R K) • x = a • x) :
    Module.Finite (R K) M := by
  let : IsScalarTower K (R K) M := ⟨by
    intro a r x
    rw [← h a (r • x),← mul_smul]
    exact congrArg (fun s : R K => s • x) (Algebra.smul_def a r)⟩
  exact Module.Finite.of_restrictScalars_finite K (R K) M

theorem finiteMiddle {n : ℕ} (m : GoodMarks K n) : Module.Finite (R K) (Rep m.val) := by
  let := actionModule m.val
  exact finiteOverRing (K:=K) (V K n) (scalar_action m.val)

theorem finiteDual : Module.Finite (R K) (DualRep K) := by
  let := nativeAction (dualMark : Marking K (DualTop K) K)
  apply finiteOverRing (K:=K) (DualTop K × K)
  intro a z
  rw [scalar_inl]
  rfl

theorem finite_models (i : Index K) : Module.Finite (R K) (Model i) := by
  rcases i with a|(b|(c|d))
  · exact inferInstanceAs (Module.Finite (R K) (R K))
  · exact finiteMiddle b.out
  · exact finiteMiddle c.out
  · exact finiteDual

section
variable {M : Type*} [AddCommGroup M] [Module K M] [Module (R K) M]
  [IsScalarTower K (R K) M] [Module.Finite K M] [FaithfulSMul (R K) M]

theorem original_exhaustive_catalog (hIMM : IsIMM (R K) M) :
    ∃! i : Index K, Nonempty (Model i ≃ₗ[R K] M) := by
  obtain ⟨U,_,hi,hl,hK⟩ := actual_IMM_necessary hIMM
  let rho := restrictedRadical (A (k:=K) (M:=M)) U
  have hd := all_admissible_dimensions rho hi hK hl
  have middle (hw : Module.finrank K (W0 (k:=K) (M:=M)) = 2) :
      ∃ i : Index K, Nonempty (Model i ≃ₗ[R K] M) := by
    obtain ⟨m,⟨e⟩⟩ | ⟨m,⟨e⟩⟩ := actual_middle_class hIMM hw
    · let a : GoodClasses K 2 := Quotient.mk _ m
      have h : FixedIso a.out.val m.val := Quotient.exact (Quotient.out_eq a)
      obtain ⟨f⟩ := h
      exact ⟨Sum.inr (Sum.inl a),⟨f.trans e⟩⟩
    · let a : GoodClasses K 3 := Quotient.mk _ m
      have h : FixedIso a.out.val m.val := Quotient.exact (Quotient.out_eq a)
      obtain ⟨f⟩ := h
      exact ⟨Sum.inr (Sum.inr (Sum.inl a)),⟨f.trans e⟩⟩
  have hc : ∃ i : Index K, Nonempty (Model i ≃ₗ[R K] M) := by
    rcases hd with ⟨_,hw⟩ | ⟨_,hw⟩ | ⟨_,hw⟩ | ⟨_,hw⟩
    · exact ⟨Sum.inl (),actual_extreme_regular hIMM hw⟩
    · exact middle hw
    · exact middle hw
    · exact ⟨Sum.inr (Sum.inr (Sum.inr ())),actual_extreme_dual hIMM hw⟩
  obtain ⟨i,⟨e⟩⟩ := hc
  refine ⟨i,⟨e⟩,?_⟩
  rintro j ⟨e'⟩
  exact model_unique j i ⟨e'.trans e.symm⟩

end

/-- No choice of a compatible field action or finite-dimensionality
    assumption on the given module is part of the input. -/
theorem classification (M : Type*) [AddCommGroup M] [Module (R K) M]
    [Module.Finite (R K) M] [FaithfulSMul (R K) M] (h : IsIMM (R K) M) :
    ∃! i : Index K, Nonempty (Model i ≃ₗ[R K] M) := by
  let : Module K M := Module.compHom M (algebraMap K (R K))
  let : IsScalarTower K (R K) M := ⟨by
    intro a r m
    change (a • r) • m = (algebraMap K (R K) a) • (r • m)
    calc
      (a • r) • m = ((algebraMap K (R K) a)*r) • m :=
        congrArg (fun s : R K => s • m) (Algebra.smul_def a r)
      _ = _ := mul_smul _ _ _⟩
  let : Module.Finite K (R K) := ringFinite
  let : Module.Finite K M := Module.Finite.trans (R K) M
  exact original_exhaustive_catalog h

theorem accepted (i : Index K) :
    Module.Finite (R K) (Model i) ∧ FaithfulSMul (R K) (Model i) ∧ IsIMM (R K) (Model i) :=
  ⟨finite_models i,every_model_accepted i⟩

def classNumber (q : ℕ) := 2 + (q^2+q+1)*(q^3+q+1) + (if q = 2 then 28 else 0)

theorem arithmetic (q : ℕ) (hq : 2 ≤ q) :
    1 + ((planeCount q*(planeCount q-1) + q^2*(q^3-1)) +
      ((planeCount q + (if q=2 then 28 else 0)) + 1)) = classNumber q := by
  unfold planeCount classNumber
  rw [Nat.add_sub_cancel]
  have h : q^2*(q^3-1) + q^2 = q^2*q^3 := by
    have hpos : 1 ≤ q^3 := by
      have : 0 < q := by omega
      exact Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ this.ne')
    calc
      _ = q^2*((q^3-1)+1) := by ring
      _ = _ := by rw [Nat.sub_add_cancel hpos]
  calc
    _ = (q^2*(q^3-1) + q^2) + (q^4+2*q^3+2*q^2+2*q+3) + (if q=2 then 28 else 0) := by ring
    _ = _ := by rw [h]; ring

theorem total [Fintype K] : Nat.card (Index K) = classNumber (Fintype.card K) := by
  let (n : ℕ) : Finite (GoodMarks K n) := Finite.of_injective
    (fun m : GoodMarks K n => (m.val : H K → Rect K n))
    (fun a b h => Subtype.ext (LinearMap.ext (congrFun h)))
  unfold Index
  rw [Nat.card_sum,Nat.card_sum,Nat.card_sum,twoCount,threeCount]
  simpa only [Nat.card_eq_fintype_card (α:=Unit),Fintype.card_unit] using
    (arithmetic (Fintype.card K) Fintype.one_lt_card)

#print axioms accepted
#print axioms classification
#print axioms model_unique
#print axioms total
end P029.ArbitraryField
