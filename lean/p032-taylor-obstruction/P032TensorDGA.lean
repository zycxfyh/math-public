/-
  P032 candidate, UNCOMPILED. Actual tensor-product algebra isomorphism
  between the base change of the Taylor algebra and the residue algebra.
  The product is Mathlib's ordinary tensor-product algebra.
-/
module
public import P032TaylorDGA
public import P032DerivedNative
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Prod
public import Mathlib.Algebra.Algebra.Tower

@[expose] public section
noncomputable section
namespace P032Taylor.FibreKoszul
open Origin TensorProduct

abbrev R := Local
abbrev K := IsLocalRing.ResidueField R
abbrev π : R →+* K := IsLocalRing.residue R
abbrev A := TaylorAlg (Xloc 0) (Xloc 1)

local instance : Algebra R (H K) := Algebra.compHom (H K) π
local instance : IsScalarTower R K (H K) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)

abbrev Vec (L : Type) := L × Three L × Three L × L

def toVec {L : Type} (p : Total L) : Vec L := (p.zero,p.one,p.two,p.three)
def fromVec {L : Type} (p : Vec L) : Total L := ⟨p.1,p.2.1,p.2.2.1,p.2.2.2⟩

def taylorCoordinates : A ≃ₗ[R] Vec R where
  toFun p := toVec p.coords
  invFun v := TaylorAlg.mk v.1 v.2.1 v.2.2.1 v.2.2.2
  left_inv p := by apply TaylorAlg.ext_coords <;> rfl
  right_inv v := by rcases v with ⟨a,b,c,d⟩; rfl
  map_add' p q := rfl
  map_smul' r p := by simp [toVec,TaylorAlg.coords_smul,smul_eq_mul]

def weightCoordinates : Vec K ≃ₗ[K] H K where
  toFun v := toWeight (fromVec v)
  invFun h := toVec (fromWeight h)
  left_inv v := by
    change toVec (fromWeight (toWeight (fromVec v)))=v
    rw [from_to_weight]
    rcases v with ⟨a,b,c,d⟩; rfl
  right_inv h := by
    change toWeight (fromVec (toVec (fromWeight h)))=h
    rw [show fromVec (toVec (fromWeight h))=fromWeight h from rfl,to_from_weight]
  map_add' p q := by
    ext i <;> first
      | fin_cases i <;> rfl
      | rfl
  map_smul' a p := by
    change toWeight (fromVec (a • p)) = H.scalarIn a * toWeight (fromVec p)
    ext i <;> first
      | fin_cases i <;> simp [fromVec,toWeight,smul_eq_mul]
      | simp [fromVec,toWeight,smul_eq_mul]

abbrev scalarBC := DerivedNative.scalarBC
abbrev threeBC := DerivedNative.threeBC

def vecBC : K ⊗[R] Vec R ≃ₗ[K] Vec K :=
  (TensorProduct.prodRight R K K R (Three R × Three R × R)).trans
    (scalarBC.prodCongr
      ((TensorProduct.prodRight R K K (Three R) (Three R × R)).trans
        (threeBC.prodCongr
          ((TensorProduct.prodRight R K K (Three R) R).trans
            (threeBC.prodCongr scalarBC)))))

def bcLinear : K ⊗[R] A ≃ₗ[K] H K :=
  ((taylorCoordinates.baseChange R K A (Vec R)).trans vecBC).trans weightCoordinates

/-- Coefficients reduce exactly on pure tensors, including all seven positive
    Taylor basis vectors. -/
theorem bcLinear_tmul (a : K) (p : A) :
    bcLinear (a ⊗ₜ[R] p)=a • toWeight (totalReduce π p.coords) := by
  change bcLinear (a ⊗ₜ[R] p)=H.scalarIn a * toWeight (totalReduce π p.coords)
  unfold bcLinear
  simp only [LinearEquiv.trans_apply,LinearEquiv.baseChange_tmul,vecBC,
    TensorProduct.prodRight_tmul,LinearEquiv.prodCongr_apply,
    DerivedNative.scalarBC_tmul,DerivedNative.threeBC_tmul]
  change toWeight (fromVec (a*π p.coords.zero,a • reduce π p.coords.one,
    a • reduce π p.coords.two,a*π p.coords.three)) = _
  ext i <;> first
    | fin_cases i <;> simp only [fromVec,toWeight,totalReduce,reduce,H.mul_scalar,
        H.mul_letters,H.mul_top,H.scalarIn_scalar,H.scalarIn_letters,H.scalarIn_top,
        Fin.cons_zero,Fin.cons_succ,Matrix.cons_val_zero,Matrix.cons_val_succ,
        mul_zero,zero_mul,add_zero,sub_zero,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> rfl
    | simp only [fromVec,toWeight,totalReduce,reduce,H.mul_scalar,
        H.mul_letters,H.mul_top,H.scalarIn_scalar,H.scalarIn_letters,H.scalarIn_top,
        mul_zero,zero_mul,add_zero,sub_zero,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]

/-- The algebra map on the original Taylor DG algebra, linear over R. -/
def residueHom : A →ₐ[R] H K where
  __ := TaylorAlg.residueAlg π (residue_var 0) (residue_var 1)
  commutes' r := by
    change toWeight (totalReduce π (TaylorAlg.scalarIn r).coords)=H.scalarIn (π r)
    ext i <;> first
      | fin_cases i <;> simp [TaylorAlg.scalarIn_apply,TaylorAlg.coords_mk,toWeight,totalReduce,reduce]
      | simp [TaylorAlg.scalarIn_apply,TaylorAlg.coords_mk,toWeight,totalReduce,reduce]

/-- Native extension of scalars in the category of algebras. -/
def fibreAlgHom : K ⊗[R] A →ₐ[K] H K :=
  AlgHom.liftEquiv R K A (H K) residueHom

theorem fibreAlgHom_eq_linear (t : K ⊗[R] A) :
    fibreAlgHom t=bcLinear t := by
  refine TensorProduct.inductionOn t ?_ ?_
  · intro a p
    rw [bcLinear_tmul]
    exact AlgHom.liftEquiv_tmul residueHom a p
  · intro p q hp hq
    simp [map_add,hp,hq]

def fibreAlgEquiv : K ⊗[R] A ≃ₐ[K] H K :=
  AlgEquiv.ofBijective fibreAlgHom (by
    constructor
    · intro p q hpq
      apply bcLinear.injective
      simpa only [fibreAlgHom_eq_linear] using hpq
    · intro h
      exact ⟨bcLinear.symm h,by rw [fibreAlgHom_eq_linear,bcLinear.apply_symm_apply]⟩)

/-- Under the actual tensor-product algebra equivalence the scalar-extended
    differential vanishes on the whole object, not just on coordinate pairs. -/
theorem fibre_total_d_zero :
    (TaylorAlg.differential (x:=Xloc 0) (y:=Xloc 1) (Xloc 2)).baseChange K=0 := by
  apply LinearMap.ext
  intro t
  apply bcLinear.injective
  refine TensorProduct.inductionOn t ?_ ?_
  · intro a p
    rw [LinearMap.baseChange_tmul,bcLinear_tmul]
    change a • TaylorAlg.residueAlg π (residue_var 0) (residue_var 1)
      (TaylorAlg.differential (Xloc 2) p)=bcLinear (0 : K ⊗[R] A)
    rw [TaylorAlg.fibre_d_zero π (residue_var 0) (residue_var 1) (residue_var 2)]
    simp
  · intro p q hp hq
    simp only [map_add] at hp hq ⊢
    rw [hp,hq]

/-- Explicit homological coefficient projections, all remaining degrees zero.
    These identify the total differential with the native projective complex. -/
def insertDegree : (n : ℕ) → DerivedNative.term n →ₗ[R] A
  | 0 => { toFun := fun r => TaylorAlg.mk r 0 0 0
           map_add' := by
             intro a b
             apply TaylorAlg.ext_coords
             all_goals simp only [TaylorAlg.coords_add (x:=Xloc 0) (y:=Xloc 1),TaylorAlg.coords_mk (x:=Xloc 0) (y:=Xloc 1),TaylorAlg.coords,TaylorAlg.mk,zero_add] <;> first | rfl | (change (0 : R)=0+0; simp) | (change (0 : Three R)=0+0; simp)
           map_smul' := by
             intro a b
             change R at b
             apply taylorCoordinates.injective
             rw [map_smul]
             change ((a • b,0,0,0) : Vec R) = a • (b,0,0,0)
             ext <;> simp [Prod.smul_fst,Prod.smul_snd] }
  | 1 => { toFun := fun v => TaylorAlg.mk 0 v 0 0
           map_add' := by
             intro a b
             apply TaylorAlg.ext_coords
             all_goals simp only [TaylorAlg.coords_add (x:=Xloc 0) (y:=Xloc 1),TaylorAlg.coords_mk (x:=Xloc 0) (y:=Xloc 1),TaylorAlg.coords,TaylorAlg.mk,zero_add] <;> first | rfl | (change (0 : R)=0+0; simp) | (change (0 : Three R)=0+0; simp)
           map_smul' := by
             intro a b
             change Three R at b
             apply taylorCoordinates.injective
             rw [map_smul]
             change ((0,a • b,0,0) : Vec R) = a • (0,b,0,0)
             ext <;> simp [Prod.smul_fst,Prod.smul_snd] }
  | 2 => { toFun := fun v => TaylorAlg.mk 0 0 v 0
           map_add' := by
             intro a b
             apply TaylorAlg.ext_coords
             all_goals simp only [TaylorAlg.coords_add (x:=Xloc 0) (y:=Xloc 1),TaylorAlg.coords_mk (x:=Xloc 0) (y:=Xloc 1),TaylorAlg.coords,TaylorAlg.mk,zero_add] <;> first | rfl | (change (0 : R)=0+0; simp) | (change (0 : Three R)=0+0; simp)
           map_smul' := by
             intro a b
             change Three R at b
             apply taylorCoordinates.injective
             rw [map_smul]
             change ((0,0,a • b,0) : Vec R) = a • (0,0,b,0)
             ext <;> simp [Prod.smul_fst,Prod.smul_snd] }
  | 3 => { toFun := fun r => TaylorAlg.mk 0 0 0 r
           map_add' := by
             intro a b
             apply TaylorAlg.ext_coords
             all_goals simp only [TaylorAlg.coords_add (x:=Xloc 0) (y:=Xloc 1),TaylorAlg.coords_mk (x:=Xloc 0) (y:=Xloc 1),TaylorAlg.coords,TaylorAlg.mk,zero_add] <;> first | rfl | (change (0 : R)=0+0; simp) | (change (0 : Three R)=0+0; simp)
           map_smul' := by
             intro a b
             change R at b
             apply taylorCoordinates.injective
             rw [map_smul]
             change ((0,0,0,a • b) : Vec R) = a • (0,0,0,b)
             ext <;> simp [Prod.smul_fst,Prod.smul_snd] }
  | _ => 0

theorem insert_d (n : ℕ) (v : DerivedNative.term (n+1)) :
    TaylorAlg.differential (Xloc 2) (insertDegree (n+1) v) =
      insertDegree n (DerivedNative.step n v) := by
  match n with
  | 0 =>
    change TaylorAlg.mk (D₁ (Xloc 0) (Xloc 1) (Xloc 2) v)
      (D₂ (Xloc 0) (Xloc 1) (Xloc 2) 0) (D₃ (Xloc 0) (Xloc 1) (Xloc 2) 0) 0 =
      (TaylorAlg.mk (D₁ (Xloc 0) (Xloc 1) (Xloc 2) v) 0 0 0 : A)
    rw [show D₂ (Xloc 0) (Xloc 1) (Xloc 2) 0 = 0 from map_zero (d₂ _ _ _),
      show D₃ (Xloc 0) (Xloc 1) (Xloc 2) 0 = 0 from map_zero (d₃ _ _ _)]
  | 1 =>
    change TaylorAlg.mk (D₁ (Xloc 0) (Xloc 1) (Xloc 2) 0)
      (D₂ (Xloc 0) (Xloc 1) (Xloc 2) v) (D₃ (Xloc 0) (Xloc 1) (Xloc 2) 0) 0 =
      (TaylorAlg.mk 0 (D₂ (Xloc 0) (Xloc 1) (Xloc 2) v) 0 0 : A)
    rw [show D₁ (Xloc 0) (Xloc 1) (Xloc 2) 0 = 0 from map_zero (d₁ _ _ _),
      show D₃ (Xloc 0) (Xloc 1) (Xloc 2) 0 = 0 from map_zero (d₃ _ _ _)]
  | 2 =>
    change TaylorAlg.mk (D₁ (Xloc 0) (Xloc 1) (Xloc 2) 0)
      (D₂ (Xloc 0) (Xloc 1) (Xloc 2) 0) (D₃ (Xloc 0) (Xloc 1) (Xloc 2) v) 0 =
      (TaylorAlg.mk 0 0 (D₃ (Xloc 0) (Xloc 1) (Xloc 2) v) 0 : A)
    rw [show D₁ (Xloc 0) (Xloc 1) (Xloc 2) 0 = 0 from map_zero (d₁ _ _ _),
      show D₂ (Xloc 0) (Xloc 1) (Xloc 2) 0 = 0 from map_zero (d₂ _ _ _)]
  | n+3 => simp [insertDegree,DerivedNative.step]

/-- The augmentation of the ring model agrees with the native resolution map. -/
theorem insert_aug (r : R) :
    TaylorAlg.rationalAug (insertDegree 0 r)=DerivedNative.augMor r := rfl

/-- The four components span the actual total module and its direct coordinates. -/
theorem all_components (p : A) :
    p=insertDegree 0 p.coords.zero+insertDegree 1 p.coords.one+
       insertDegree 2 p.coords.two+insertDegree 3 p.coords.three :=
  TaylorAlg.degree_split p

end P032Taylor.FibreKoszul
