/- Actual native transport of the original faithful IMM module to its
   square-zero action on the intrinsic radical and a complement. -/
import SplitThreeGenericNecessity
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
set_option autoImplicit false
namespace P029.OriginalBridge
open scoped Pointwise
open P029.SplitRing P029.AbstractRepresentation P029.GenericNecessity P029.ActualIMM
variable {k : Type*} [Field k]
variable {M : Type*} [AddCommGroup M] [Module k M] [Module (R k) M]
  [IsScalarTower k (R k) M]
abbrev A := originalAction (k:=k) (M:=M)
abbrev W0 := Radical (A (k:=k) (M:=M))

noncomputable def actualCoords (U:Submodule k M) (h:IsCompl U (W0 (k:=k) (M:=M))) :
    letI:=nativeAction (restrictedRadical (A (k:=k) (M:=M)) U)
    (U×W0 (k:=k) (M:=M))≃ₗ[R k] M := by
  letI:=nativeAction (restrictedRadical (A (k:=k) (M:=M)) U)
  let e:=coordsEquiv U (W0 (k:=k) (M:=M)) h
  exact {
    toEquiv:=e.toEquiv
    map_add':=e.map_add
    map_smul':=by
      intro r z
      change e (r • z)=r • e z
      rw [generalAction]
      exact (abstract_action_formula (A (k:=k) (M:=M)) U h r z).symm }

theorem imm_preserved {R0 : Type*} [CommRing R0] {X Y:Type*}
    [AddCommGroup X][Module R0 X][AddCommGroup Y][Module R0 Y]
    (e:X≃ₗ[R0] Y)(hY:IsIMM R0 Y):IsIMM R0 X:=by
  intro f
  let g:=e.toLinearMap.comp (f.comp e.symm.toLinearMap)
  obtain ⟨I,hI⟩:=hY g
  refine ⟨I,?_⟩
  have hmap:(LinearMap.range g).map e.symm.toLinearMap=LinearMap.range f:=by
    ext x
    constructor
    · rintro ⟨y,⟨z,rfl⟩,rfl⟩
      exact ⟨e.symm z,by simp [g]⟩
    · rintro ⟨z,rfl⟩
      refine ⟨g (e z),⟨e z,rfl⟩,?_⟩
      simp [g]
  rw [hI,Submodule.map_smul'',Submodule.map_top,LinearMap.range_eq_top.mpr e.symm.surjective] at hmap
  exact hmap.symm

theorem original_intrinsic_imm (hIMM:IsIMM (R k) M) (U:Submodule k M)
    (h:IsCompl U (W0 (k:=k) (M:=M))) :
    letI:=nativeAction (restrictedRadical (A (k:=k) (M:=M)) U)
    IsIMM (R k) (U×W0 (k:=k) (M:=M)):=by
  letI:=nativeAction (restrictedRadical (A (k:=k) (M:=M)) U)
  exact imm_preserved (actualCoords U h) hIMM

variable {X Y:Type*}[AddCommGroup X][Module k X][AddCommGroup Y][Module k Y]
  [Module.Finite k X][Module.Finite k Y]

theorem injective_mark_nonzero_factors (rho:Marking k X Y) (hi:Function.Injective rho):
    (∃ x:X,x≠0) ∧ (∃ y:Y,y≠0):=by
  classical
  have hn:(Pi.single 0 1:H k)≠0:=by intro h; simpa using congrFun h 0
  constructor
  · by_contra no
    push_neg at no
    apply hn
    apply hi
    ext x
    rw [no x]
    simp
  · by_contra no
    push_neg at no
    apply hn
    apply hi
    ext x
    rw [no (rho (Pi.single 0 1) x),no (rho 0 x)]

theorem unit_functional (x:X)(hx:x≠0):
    ∃ phi:X→ₗ[k] k,∃ u:X,phi u=1:=by
  letI:Nontrivial X:=⟨⟨x,0,hx⟩⟩
  let b:=Module.finBasis k X
  have hd:0<Module.finrank k X:=Module.finrank_pos
  let i:Fin (Module.finrank k X):=⟨0,hd⟩
  exact ⟨b.coord i,b i,by simp⟩

/-- Actual original module, intrinsic complement chosen by the theorem,
    has injective radical marking, every W-line realized, and kernel zero.
    The necessary condition is not taken as an input hypothesis. -/
theorem actual_IMM_necessary [Module.Finite k M][FaithfulSMul (R k) M]
    (hIMM:IsIMM (R k) M) :
    ∃ U:Submodule k M,∃ h:IsCompl U (W0 (k:=k) (M:=M)),
      let rho:=restrictedRadical (A (k:=k) (M:=M)) U
      Function.Injective rho ∧
      (∀ w:W0 (k:=k) (M:=M),w≠0→∃ a:H k,(∃ x:U,rho a x=w)∧
        ∀ x:U,∃ c:k,rho a x=c • w) ∧
      (∀ x:U,(∀ a:H k,rho a x=0)→x=0) := by
  obtain ⟨U,h⟩:=exists_isCompl (W0 (k:=k) (M:=M))
  let rho:=restrictedRadical (A (k:=k) (M:=M)) U
  have hi:Function.Injective rho:=faithful_radical_mark U h.symm
  obtain ⟨⟨x,hx⟩,⟨y,hy⟩⟩:=injective_mark_nonzero_factors rho hi
  obtain ⟨phi,u,hu⟩:=unit_functional (k:=k) x hx
  have himm:=original_intrinsic_imm hIMM U h.symm
  exact ⟨U,h.symm,hi,original_IMM_line_coverage rho phi u hu himm,
    original_IMM_common_kernel rho phi u hu y hy himm⟩

/-- A line-realized basis gives a linearly independent collection of
    marked radical elements. In particular the intrinsic radical has
    dimension at most three. -/
theorem line_coverage_radical_bound (rho:Marking k X Y)
    (hl:∀ w:Y,w≠0→∃ h:H k,(∃ x:X,rho h x=w)∧∀ x:X,∃ c:k,rho h x=c • w):
    Module.finrank k Y≤3:=by
  classical
  let b:=Module.finBasis k Y
  choose h chooseX hline using fun i:Fin (Module.finrank k Y)=>hl (b i) (b.ne_zero i)
  choose x hx using chooseX
  have hli:LinearIndependent k h:=by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    have he:=congrArg (fun a:H k=>b.coord j (rho a (x j))) hc
    have hz:∑ i,c i * b.coord j (rho (h i) (x j))=0:=by
      simpa [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul] using he
    have hterm (i:Fin (Module.finrank k Y)) :
        b.coord j (rho (h i) (x j))=if i=j then 1 else 0:=by
      by_cases e:i=j
      · subst i; simp [hx j]
      · obtain ⟨a,ha⟩:=hline i (x j)
        rw [ha,map_smul]
        simp [e,Ne.symm e]
    simpa [hterm,mul_ite,Finset.sum_ite_eq'] using hz
  have hb:=hli.fintype_card_le_finrank
  simpa [H] using hb

#print axioms actualCoords
#print axioms imm_preserved
#print axioms actual_IMM_necessary
#print axioms line_coverage_radical_bound
end P029.OriginalBridge
