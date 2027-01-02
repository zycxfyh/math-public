/-
  P032 candidate, UNCOMPILED. The native ModuleCat projective resolution and
  actual extension of scalars to the residue field; no bespoke Tor object.
  This establishes the underlying derived tensor, not yet the monoidal/DGA
  scalar extension structure on its total algebra.
-/
module
public import P032Bridge
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.CategoryTheory.Abelian.LeftDerived
public import Mathlib.LinearAlgebra.TensorProduct.Prod
public import Mathlib.LinearAlgebra.Basis.Prod

@[expose] public section
noncomputable section
namespace P032Taylor.DerivedNative
open Origin CategoryTheory Limits TensorProduct ChainComplex HomologicalComplex
open scoped ZeroObject ChangeOfRings

abbrev R := Local
abbrev S := Target
abbrev K := IsLocalRing.ResidueField R
abbrev x := Xloc 0
abbrev y := Xloc 1
abbrev z := Xloc 2
abbrev π : R →+* K := IsLocalRing.residue R

def term : ℕ → ModuleCat.{0} R
  | 0 => ModuleCat.of R R
  | 1 => ModuleCat.of R (Three R)
  | 2 => ModuleCat.of R (Three R)
  | 3 => ModuleCat.of R R
  | _ => 0

def step : (n : ℕ) → term (n+1) ⟶ term n
  | 0 => ModuleCat.ofHom (d₁ x y z)
  | 1 => ModuleCat.ofHom (d₂ x y z)
  | 2 => ModuleCat.ofHom (d₃ x y z)
  | _ => 0

theorem square (n : ℕ) : step (n+1) ≫ step n = 0 := by
  match n with
  | 0 =>
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro u
    exact D₁_D₂ x y z u
  | 1 =>
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro u
    exact D₂_D₃ x y z u
  | n+2 => simp [step]

def complex : ChainComplex (ModuleCat.{0} R) ℕ := ChainComplex.of term step square

@[simp] theorem complex_step (n : ℕ) : complex.d (n+1) n = step n :=
  ChainComplex.of_d _ _ n

def augLin : R →ₗ[R] S where
  toFun := Origin.quotient
  map_add' := map_add Origin.quotient
  map_smul' a b := by
    change Origin.quotient (a*b) = (algebraMap R S a)*Origin.quotient b
    rw [map_mul]
    rfl

def augMor : complex.X 0 ⟶ ModuleCat.of R S := ModuleCat.ofHom augLin

theorem aug_comm : complex.d 1 0 ≫ augMor = 0 := by
  rw [complex_step 0]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro u
  exact (Origin.exact₀ _).mpr ⟨u,rfl⟩

def aug : complex ⟶ (ChainComplex.single₀ (ModuleCat.{0} R)).obj (ModuleCat.of R S) :=
  (ChainComplex.toSingle₀Equiv _ _).symm ⟨augMor,aug_comm⟩

@[simp] theorem aug_zero : aug.f 0 = augMor :=
  ChainComplex.toSingle₀Equiv_symm_apply_f_zero augMor aug_comm

theorem native_exact_positive (n : ℕ) : complex.ExactAt (n+1) := by
  match n with
  | 0 =>
    apply (HomologicalComplex.exactAt_iff' complex 2 1 0 ((ComplexShape.down ℕ).prev_eq' (by rfl : (ComplexShape.down ℕ).Rel 2 1)) ((ComplexShape.down ℕ).next_eq' (by rfl : (ComplexShape.down ℕ).Rel 1 0))).mpr
    apply (ShortComplex.moduleCat_exact_iff _).mpr
    intro u hu
    change D₁ x y z u=0 at hu
    exact (exact₁ Origin.local_regular u).mp hu
  | 1 =>
    apply (HomologicalComplex.exactAt_iff' complex 3 2 1 ((ComplexShape.down ℕ).prev_eq' (by rfl : (ComplexShape.down ℕ).Rel 3 2)) ((ComplexShape.down ℕ).next_eq' (by rfl : (ComplexShape.down ℕ).Rel 2 1))).mpr
    apply (ShortComplex.moduleCat_exact_iff _).mpr
    intro u hu
    change D₂ x y z u=0 at hu
    exact (exact₂ Origin.local_regular u).mp hu
  | 2 =>
    apply (HomologicalComplex.exactAt_iff' complex 4 3 2 ((ComplexShape.down ℕ).prev_eq' (by rfl : (ComplexShape.down ℕ).Rel 4 3)) ((ComplexShape.down ℕ).next_eq' (by rfl : (ComplexShape.down ℕ).Rel 3 2))).mpr
    apply (ShortComplex.moduleCat_exact_iff _).mpr
    intro u hu
    change D₃ x y z u=0 at hu
    have hz : D₃ x y z u=D₃ x y z 0 := by rw [hu]; exact (map_zero (d₃ x y z)).symm
    have hzero := exact₃ Origin.local_regular hz
    refine ⟨0, ?_⟩
    rw [map_zero]
    exact hzero.symm
  | n+3 =>
    apply HomologicalComplex.ExactAt.of_isZero
    change IsZero (0 : ModuleCat.{0} R)
    exact isZero_zero _
theorem aug_quasiIso : QuasiIso aug := by
  apply (quasiIso_iff aug).mpr
  intro n
  cases n with
  | zero =>
    rw [ChainComplex.quasiIsoAt₀_iff]
    rw [ShortComplex.quasiIso_iff_of_zeros'
      _ (by simp [complex,ChainComplex.of.d] <;> rfl)
        (by simp [HomologicalComplex.single_obj_d])
        (by simp [HomologicalComplex.single_obj_d])]
    constructor
    · apply (ShortComplex.moduleCat_exact_iff _).mpr
      intro r hr
      have h : augMor r=0 := by simpa [aug_zero] using hr
      exact (Origin.exact₀ r).mp h
    · rw [ModuleCat.epi_iff_surjective]
      change Function.Surjective augMor
      exact Origin.quotient_surjective
  | succ n =>
    exact (quasiIsoAt_iff_exactAt' _ _ (exactAt_succ_single_obj _ _)).mpr
      (native_exact_positive n)

theorem term_projective (n : ℕ) : Projective (term n) := by
  match n with
  | 0 =>
    change Projective (ModuleCat.of R R)
    exact ModuleCat.projective_of_free (Module.Free.chooseBasis R R)
  | 1 =>
    change Projective (ModuleCat.of R (Three R))
    exact ModuleCat.projective_of_free (Module.Free.chooseBasis R (Three R))
  | 2 =>
    change Projective (ModuleCat.of R (Three R))
    exact ModuleCat.projective_of_free (Module.Free.chooseBasis R (Three R))
  | 3 =>
    change Projective (ModuleCat.of R R)
    exact ModuleCat.projective_of_free (Module.Free.chooseBasis R R)
  | n+4 => exact (isZero_zero (ModuleCat.{0} R)).projective

/-- This is the actual Mathlib projective-resolution object of the local quotient. -/
def resolution : ProjectiveResolution (ModuleCat.of R S) where
  complex := complex
  projective := term_projective
  π := aug
  quasiIso := aug_quasiIso

def baseChange : ModuleCat.{0} R ⥤ ModuleCat.{0} K := ModuleCat.extendScalars π

instance : baseChange.Additive where
  map_add := by
    intro X Y f g
    apply ModuleCat.ExtendScalars.hom_ext
    intro v
    change (1 : K) ⊗ₜ[R,π] (f v + g v) = (1 : K) ⊗ₜ[R,π] f v + (1 : K) ⊗ₜ[R,π] g v
    exact TensorProduct.tmul_add _ _ _

def fibre : ChainComplex (ModuleCat.{0} K) ℕ :=
  (baseChange.mapHomologicalComplex (ComplexShape.down ℕ)).obj complex


/-- The actual scalar and rank-three base-change isomorphisms. -/
def scalarBC : K ⊗[R] R ≃ₗ[K] K :=
  TensorProduct.AlgebraTensorModule.rid R K K

def threeBC : K ⊗[R] Three R ≃ₗ[K] Three K :=
  (TensorProduct.prodRight R K K R (R×R)).trans
    (scalarBC.prodCongr ((TensorProduct.prodRight R K K R R).trans
      (scalarBC.prodCongr scalarBC)))

@[simp] theorem scalarBC_tmul (a : K) (r : R) : scalarBC (a ⊗ₜ[R] r)=a*π r := by
  rw [scalarBC, TensorProduct.AlgebraTensorModule.rid_tmul]
  change π r * a = a * π r
  exact mul_comm _ _

@[simp] theorem threeBC_tmul (a : K) (v : Three R) :
    threeBC (a ⊗ₜ[R] v) = a • reduce π v := by
  rcases v with ⟨r,s,t⟩
  simp [threeBC,reduce,smul_eq_mul]

theorem stepBC_zero (n : ℕ) : baseChange.map (step n)=0 := by
  match n with
  | 0 =>
    apply ModuleCat.ExtendScalars.hom_ext
    intro v
    apply scalarBC.injective
    change scalarBC ((1 : K) ⊗ₜ[R] D₁ x y z v) = scalarBC 0
    obtain ⟨h,_,_⟩ := minimal π x y z (residue_var 0) (residue_var 1) (residue_var 2)
    simp [h v]
  | 1 =>
    apply ModuleCat.ExtendScalars.hom_ext
    intro v
    apply threeBC.injective
    change threeBC ((1 : K) ⊗ₜ[R] D₂ x y z v) = threeBC 0
    obtain ⟨_,h,_⟩ := minimal π x y z (residue_var 0) (residue_var 1) (residue_var 2)
    simp [h v]
  | 2 =>
    apply ModuleCat.ExtendScalars.hom_ext
    intro t
    apply threeBC.injective
    change threeBC ((1 : K) ⊗ₜ[R] D₃ x y z t) = threeBC 0
    obtain ⟨_,_,h⟩ := minimal π x y z (residue_var 0) (residue_var 1) (residue_var 2)
    simp [h t]
  | n+3 => simp [step]

theorem fibre_d_zero (i j : ℕ) : fibre.d i j=0 := by
  change baseChange.map (complex.d i j)=0
  by_cases h : j+1=i
  · subst i
    rw [complex_step]
    exact stepBC_zero j
  · rw [show complex.d i j=0 from ChainComplex.of_d_ne _ _ h]
    simp

def homologyTermIso (n : ℕ) : fibre.homology n ≅ fibre.X n :=
  (fibre.isoHomologyι n ((ComplexShape.down ℕ).next n) rfl (fibre_d_zero _ _)) ≪≫
    (fibre.pOpcyclesIso ((ComplexShape.down ℕ).prev n) n rfl (fibre_d_zero _ _)).symm

/-- The actual left-derived extension-of-scalars object computes Tor in
    every degree. This uses Mathlib's projective resolution theorem. -/
def actualTor (n : ℕ) :
    ((baseChange.leftDerived n).obj (ModuleCat.of R S)) ≅ fibre.X n :=
  (resolution.isoLeftDerivedObj baseChange n) ≪≫ homologyTermIso n

end P032Taylor.DerivedNative
