/- P029: arbitrary field, actual 3D subspace of native 2x2 matrices
   is in one of two left/right orbits. Source candidate; NOT compiled.
   No binary-space census, no dependence on assumed normal form. -/
import SplitThreeHyperplaneClassCounts
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
set_option autoImplicit false
namespace P029.HyperplaneExhaustive
open P029.NativeCriterion P029.NativeHyperplanes P029.SplitRing
open P029.FixedRingIso P029.MarkingOrbits P029.HyperplaneStabilizers
variable {k : Type*} [Field k]

def traceDual (B : M2 k) : M2 k→ₗ[k] k where
  toFun h:=B 0 0*h 0 0+B 0 1*h 1 0+B 1 0*h 0 1+B 1 1*h 1 1
  map_add' x y:=by simp [mul_add]; ring
  map_smul' r x:=by simp [Matrix.smul_apply,smul_eq_mul]; ring

theorem traceDual_eq (B h : M2 k) : traceDual B h=Matrix.trace (B*h) := by
  simp [traceDual,Matrix.trace,Matrix.mul_apply,Fin.sum_univ_two]
  ring

/-- Any native linear functional is a trace pairing with a literal
    coefficient matrix. The proof uses only four coordinate basis elements. -/
theorem all_functionals (f : M2 k→ₗ[k] k) :
    ∃ B : M2 k,traceDual B=f := by
  let E00 : M2 k:=!![1,0;0,0]
  let E01 : M2 k:=!![0,1;0,0]
  let E10 : M2 k:=!![0,0;1,0]
  let E11 : M2 k:=!![0,0;0,1]
  let B : M2 k:=!![f E00,f E10;f E01,f E11]
  refine ⟨B,LinearMap.ext ?_⟩
  intro h
  have hx : h=h 0 0 • E00+h 0 1 • E01+h 1 0 • E10+h 1 1 • E11 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [E00,E01,E10,E11,Matrix.smul_apply,smul_eq_mul]
  calc
    traceDual B h =
      h 0 0*f E00+h 0 1*f E01+h 1 0*f E10+h 1 1*f E11 := by
        simp [traceDual,B]; ring
    _ = f (h 0 0 • E00+h 0 1 • E01+h 1 0 • E10+h 1 1 • E11) := by simp [map_add,map_smul,smul_eq_mul]
    _ = f h := congrArg f hx.symm

theorem hyperplane_has_dual (T : Submodule k (M2 k)) (hd:Module.finrank k T=3) :
    ∃ B : M2 k,B≠0 ∧ T=(traceDual B).ker := by
  classical
  have hdim:=T.finrank_quotient_add_finrank
  have hmat : Module.finrank k (M2 k)=4 := by simp [M2,Module.finrank_matrix]
  rw [hd,hmat] at hdim
  have hq : Module.finrank k (M2 k ⧸ T)=Module.finrank k k := by
    simp; omega
  let e : (M2 k ⧸ T)≃ₗ[k] k:=LinearEquiv.ofFinrankEq _ _ hq
  let f:=e.toLinearMap.comp T.mkQ
  have hf:Function.Surjective f:=e.surjective.comp T.mkQ_surjective
  obtain ⟨B,hB⟩:=all_functionals f
  refine ⟨B,?_,?_⟩
  · intro hz
    obtain ⟨x,hx⟩:=hf 1
    rw [← hB,hz] at hx
    simpa [traceDual] using hx
  · ext h
    rw [hB,LinearMap.mem_ker]
    change h∈T ↔ e (T.mkQ h)=0
    rw [← e.map_zero, e.injective.eq_iff]
    exact (Submodule.Quotient.mk_eq_zero T).symm

def swap : M2 k:=!![0,1;1,0]

theorem swap_sq : (swap : M2 k)*swap=1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [swap,Matrix.mul_apply,Fin.sum_univ_two]

def swapUnit : (M2 k)ˣ := ⟨swap,swap,swap_sq,swap_sq⟩

def pivot (i : Fin 2) : (M2 k)ˣ := if i=0 then 1 else swapUnit

theorem pivot_nonzero_entry (B : M2 k) (i j : Fin 2) :
    (((pivot (k:=k) i).val*B*(pivot (k:=k) j).val : M2 k)) 0 0=B i j := by
  fin_cases i <;> fin_cases j <;>
    simp [pivot,swapUnit,swap,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two]

def E01 : M2 k:=!![0,1;0,0]

/-- Elementary row and column operations turn every nonzero singular
    2x2 matrix into E01. Works in all characteristics, including F2. -/
theorem rank_one_dual (B : M2 k) (hne:B≠0) (hn:¬IsUnit B) :
    ∃ P Q : (M2 k)ˣ, P.val*B*Q.val=E01 := by
  classical
  have hx : ∃ i j,B i j≠0 := by
    by_contra no
    push_neg at no
    apply hne
    ext i j; exact no i j
  obtain ⟨i,j,hij⟩:=hx
  let U:=pivot (k:=k) i
  let V:=pivot (k:=k) j
  let C:=U.val*B*V.val
  let a:=C 0 0
  let b:=C 0 1
  let c:=C 1 0
  let e:=C 1 1
  have ha:a≠0:=by simpa [a,C,U,V,pivot_nonzero_entry] using hij
  have hc:¬IsUnit C:=by
    intro h
    apply hn
    have h' := (U⁻¹).isUnit.mul (h.mul (V⁻¹).isUnit)
    simpa [C,Matrix.mul_assoc] using h'
  have hdet:Matrix.det C=0:=by
    by_contra h
    exact hc ((Matrix.isUnit_iff_isUnit_det C).mpr (isUnit_iff_ne_zero.mpr h))
  have hrel:a*e=b*c:=by simpa [Matrix.det_fin_two,a,b,c,e,sub_eq_zero] using hdet
  let L : M2 k:=!![a⁻¹,0;-c*a⁻¹,1]
  let R : M2 k:=!![1,-b*a⁻¹;0,1]
  have hL:IsUnit L:=by
    apply (Matrix.isUnit_iff_isUnit_det L).mpr
    simp [Matrix.det_fin_two,L,ha,isUnit_iff_ne_zero]
  have hR:IsUnit R:=by
    apply (Matrix.isUnit_iff_isUnit_det R).mpr
    simp [Matrix.det_fin_two,R]
  obtain ⟨l,hl⟩:=hL
  obtain ⟨r,hr⟩:=hR
  have he0:e=c*a⁻¹*b:=by
    field_simp [ha]
    linear_combination hrel
  have hflat:C=!![a,b;c,e]:=by ext u v; fin_cases u <;> fin_cases v <;> rfl
  have hnormal:L*C*R=!![1,0;0,0]:=by
    rw [hflat,he0]
    ext u v
    fin_cases u <;> fin_cases v <;>
      simp [L,R,Matrix.mul_apply,Fin.sum_univ_two,ha]
    all_goals field_simp [ha] <;> ring
  refine ⟨l*U,V*r*swapUnit,?_⟩
  change l.val*U.val*B*(V.val*r.val*swap)=E01
  rw [hl,hr]
  calc
    L*U.val*B*(V.val*R*swap)=L*C*R*swap:=by simp [C,Matrix.mul_assoc]
    _=E01:=by rw [hnormal]; ext u v; fin_cases u <;> fin_cases v <;> simp [E01,swap,Matrix.mul_apply,Fin.sum_univ_two]

theorem dual_transform (B h : M2 k) (P Q : (M2 k)ˣ) :
    traceDual B (((P⁻¹,Q) : LR k 2) • h)=traceDual (P.val*B*Q.val) h := by
  have h1 : ((P⁻¹,Q) : LR k 2) • h=Q.val*h*P.val := by
    simp [matrix_smul_eq,onMatrix]
  rw [h1,traceDual_eq,traceDual_eq]
  calc
    Matrix.trace (B*(Q.val*h*P.val))=Matrix.trace ((B*Q.val*h)*P.val):=by simp [Matrix.mul_assoc]
    _=Matrix.trace (P.val*(B*Q.val*h)):=Matrix.trace_mul_comm _ _
    _=Matrix.trace ((P.val*B*Q.val)*h):=by simp [Matrix.mul_assoc]

theorem upper_is_dual : (upperT : Submodule k (M2 k))=(traceDual E01).ker := by
  ext h
  change h 1 0=0 ↔ traceDual E01 h=0
  simp [traceDual,E01]

theorem trace_is_dual : (traceT : Submodule k (M2 k))=(traceDual (1:M2 k)).ker := by
  ext h
  change h 0 0+h 1 1=0 ↔ traceDual 1 h=0
  simp [traceDual]

/-- Exhaustion by actual native group orbit. This will be consumed by the
    fixed-ring marking quotient code, not a new classification registry. -/
theorem all_hyperplane_orbits (T : Submodule k (M2 k))
    (hd:Module.finrank k T=3) :
    (∃ g : LR k 2,∀ h:M2 k,h∈upperT ↔ g • h∈T) ∨
    (∃ g : LR k 2,∀ h:M2 k,h∈traceT ↔ g • h∈T) := by
  obtain ⟨B,hne,hB⟩:=hyperplane_has_dual T hd
  by_cases hb:IsUnit B
  · right
    obtain ⟨b,rfl⟩:=hb
    refine ⟨(b,1),?_⟩
    intro h
    rw [trace_is_dual,hB,LinearMap.mem_ker,LinearMap.mem_ker]
    rw [show ((b,1) : LR k 2)=(b⁻¹⁻¹,1) by simp,dual_transform]
    simp
  · left
    obtain ⟨P,Q,hPQ⟩:=rank_one_dual B hne hb
    refine ⟨(P⁻¹,Q),?_⟩
    intro h
    rw [upper_is_dual,hB,LinearMap.mem_ker,LinearMap.mem_ker,dual_transform,hPQ]

#print axioms all_functionals
#print axioms hyperplane_has_dual
#print axioms rank_one_dual
#print axioms all_hyperplane_orbits
end P029.HyperplaneExhaustive
