/- Original arbitrary-dimensional action criterion forces extreme pairs
   (u,w)=(3,1) or (1,3), not just their canonical examples. -/
import SplitThreeOriginalBridge
set_option autoImplicit false
namespace P029.DimensionExtremes
open scoped BigOperators
open P029.SplitRing P029.GenericNecessity P029.OriginalBridge
variable {k : Type*} [Field k] {X Y : Type*}
  [AddCommGroup X][Module k X][Module.Finite k X]
  [AddCommGroup Y][Module k Y][Module.Finite k Y]

def Covered (rho:Marking k X Y):Prop :=
  ∀ w:Y,w≠0→∃ h:H k,(∃ x:X,rho h x=w)∧∀ x:X,∃ c:k,rho h x=c • w

def KernelZero (rho:Marking k X Y):Prop :=
  ∀ x:X,(∀ h:H k,rho h x=0)→x=0

theorem ambient_dim_lower (rho:Marking k X Y)(hi:Function.Injective rho):
    3≤Module.finrank k X*Module.finrank k Y:=by
  have h:=LinearMap.finrank_le_finrank_of_injective hi
  simpa [H,Module.finrank_linearMap,Nat.mul_comm] using h

theorem radical_one_top_three (rho:Marking k X Y)(hi:Function.Injective rho)
    (hK:KernelZero rho)(hw:Module.finrank k Y=1):Module.finrank k X=3:=by
  let L:X→ₗ[k] (H k→ₗ[k] Y):=rho.flip
  have hinj:Function.Injective L:=by
    intro a b h
    apply sub_eq_zero.mp
    apply hK
    intro c
    have he:=congrArg (fun f:H k→ₗ[k] Y=>f c) h
    change rho c a=rho c b at he
    rw [map_sub,he,sub_self]
  have hup:=LinearMap.finrank_le_finrank_of_injective hinj
  have hlo:=ambient_dim_lower rho hi
  simp [H,Module.finrank_linearMap,hw] at hup hlo
  exact le_antisymm hup hlo

theorem realized_basis (rho:Marking k X Y)(b:Module.Basis (Fin 3) k Y)(hl:Covered rho):
    ∃ h:Fin 3→H k,∃ x:Fin 3→X,
      (∀ i,rho (h i) (x i)=b i) ∧
      (∀ i z,∃ c:k,rho (h i) z=c • b i) ∧ LinearIndependent k h:=by
  classical
  choose h chooseX hline using fun i:Fin 3=>hl (b i) (b.ne_zero i)
  choose x hx using chooseX
  refine ⟨h,x,hx,hline,?_⟩
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  have he:=congrArg (fun a:H k=>b.coord j (rho a (x j))) hc
  have hz:∑ i,c i*b.coord j (rho (h i) (x j))=0:=by
    simpa [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul] using he
  have hterm (i:Fin 3):b.coord j (rho (h i) (x j))=if i=j then 1 else 0:=by
    by_cases e:i=j
    · subst i; simp [hx j]
    · obtain ⟨a,ha⟩:=hline i (x j)
      rw [ha,map_smul]
      simp [e,Ne.symm e]
  simpa [hterm,mul_ite,Finset.sum_ite_eq'] using hz

theorem radical_three_top_one (rho:Marking k X Y)(hi:Function.Injective rho)
    (hK:KernelZero rho)(hl:Covered rho)(hw:Module.finrank k Y=3):
    Module.finrank k X=1:=by
  classical
  let b:=Module.finBasisOfFinrankEq k Y hw
  obtain ⟨h,x,hx,hline,hli⟩:=realized_basis rho b hl
  let B:=basisOfLinearIndependentOfCardEqFinrank hli (by simp [H])
  have hB : ∀ i:Fin 3,B i=h i:=by
    intro i
    exact congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hli (by simp [H])) i
  let ell (i:Fin 3):X→ₗ[k] k:=(b.coord i).comp (rho (h i))
  have one_line (i:Fin 3)(z:X):rho (h i) z=ell i z • b i:=by
    obtain ⟨c,hc⟩:=hline i z
    rw [hc]
    simp [ell,hc]
  have eval_coeff (a:H k)(z:X)(i:Fin 3):
      b.coord i (rho a z)=B.repr a i*ell i z:=by
    have he:=congrArg (fun q:H k=>b.coord i (rho q z)) (B.sum_repr a)
    have ht (j:Fin 3):b.coord i (rho (B j) z)=(if j=i then ell i z else 0):=by
      rw [hB,one_line,map_smul]
      by_cases e:j=i
      · subst j; simp
      · simp [e,Ne.symm e]
    simpa only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,ht,mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true] using he.symm
  have each (j:Fin 3)(hj:j≠0)(z:X)(hz:ell 0 z=0):ell j z=0:=by
    have hne:b 0+b j≠0:=by
      intro he
      have hc:=congrArg (b.coord j) he
      simp [hj,Ne.symm hj] at hc
    obtain ⟨a,⟨v,hv⟩,hall⟩:=hl (b 0+b j) hne
    have coeffnz:B.repr a j≠0:=by
      intro h0
      have he:=eval_coeff a v j
      rw [hv,h0,zero_mul,map_add] at he
      simp [hj,Ne.symm hj] at he
    obtain ⟨c,hc⟩:=hall z
    have h0:=eval_coeff a z 0
    rw [hz,mul_zero,hc,map_smul,map_add] at h0
    have hc0:c=0:=by simpa [hj,Ne.symm hj,smul_eq_mul] using h0
    have hj':=eval_coeff a z j
    rw [hc,hc0,zero_smul,map_zero] at hj'
    exact (mul_eq_zero.mp hj'.symm).resolve_left coeffnz
  have inj:Function.Injective (ell 0):=by
    intro z z' he
    apply sub_eq_zero.mp
    apply hK
    intro a
    have hzero:ell 0 (z-z')=0:=by rw [map_sub,he,sub_self]
    have all (i:Fin 3):ell i (z-z')=0:=by
      by_cases hi:i=0
      · simpa [hi] using hzero
      · exact each i hi _ hzero
    apply b.ext_elem
    intro i
    change b.coord i (rho a (z-z'))=b.coord i 0
    rw [eval_coeff,map_zero,all,mul_zero]
  have hup:=LinearMap.finrank_le_finrank_of_injective inj
  have hlo:=ambient_dim_lower rho hi
  simp [hw] at hlo
  simp at hup
  omega

#print axioms radical_one_top_three
#print axioms realized_basis
#print axioms radical_three_top_one
end P029.DimensionExtremes
