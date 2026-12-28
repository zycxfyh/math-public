/- Original arbitrary U, radical dimension two: no possible fourth
   independent top direction. This is not an assumption of normal form. -/
import SplitThreeDimensionExtremes
set_option autoImplicit false
namespace P029.DimensionMiddle
open scoped BigOperators
open P029.SplitRing P029.GenericNecessity P029.OriginalBridge P029.DimensionExtremes
variable {k : Type*} [Field k] {X Y : Type*}
  [AddCommGroup X][Module k X][Module.Finite k X]
  [AddCommGroup Y][Module k Y][Module.Finite k Y]

theorem basis3_kills (rho:Marking k X Y)(h:Fin 3→H k)
    (hi:LinearIndependent k h)(x:X)(hx:∀ i,rho (h i) x=0):
    ∀ a:H k,rho a x=0:=by
  let B:=basisOfLinearIndependentOfCardEqFinrank hi (by simp [H])
  have hb:∀ i:Fin 3,B i=h i:=by
    intro i
    exact congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hi (by simp [H])) i
  intro a
  have he:=congrArg (fun c:H k=>rho c x) (B.sum_repr a)
  simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,hb,hx,smul_zero,Finset.sum_const_zero] at he
  exact he.symm

def comb2 (a b:H k):(Fin 2→k)→ₗ[k] H k where
  toFun z:=z 0 • a+z 1 • b
  map_add' x y:=by simp [add_smul]; abel
  map_smul' c z:=by simp [smul_add,smul_smul]

theorem comb2_not_surj (a b:H k):¬ Function.Surjective (comb2 a b):=by
  intro hs
  have h:=LinearMap.finrank_le_finrank_of_surjective hs
  simp [H] at h

theorem extend_basis (a b:H k)(hinj:Function.Injective (comb2 a b)):
    ∃ g:H k,LinearIndependent k ![a,b,g]:=by
  classical
  have h:=comb2_not_surj a b
  unfold Function.Surjective at h
  push_neg at h
  obtain ⟨g,hg⟩:=h
  refine ⟨g,?_⟩
  rw [Fintype.linearIndependent_iff]
  intro z hz i
  simp [Fin.sum_univ_three] at hz
  have h2:z 2=0:=by
    by_contra hn
    apply hg ![-z 0/z 2,-z 1/z 2]
    have he:z 2 • g= -(z 0 • a+z 1 • b):=by
      have hh:=congrArg (fun v:H k=>v-(z 0 • a+z 1 • b)) hz
      abel_nf at hh ⊢
      exact hh
    calc
      comb2 a b ![-z 0/z 2,-z 1/z 2]=(-(z 2)⁻¹) • (z 0 • a+z 1 • b):=by
        change (-z 0/z 2) • a+(-z 1/z 2) • b=_
        rw [smul_add,smul_smul,smul_smul]
        congr 1 <;> congr 1 <;> ring
      _=(z 2)⁻¹ • (z 2 • g):=by rw [he,smul_neg,neg_smul]
      _=g:=by rw [smul_smul,inv_mul_cancel₀ hn,one_smul]
  have h01:comb2 a b ![z 0,z 1]=comb2 a b 0:=by
    simpa [comb2,h2] using hz
  have he:=hinj h01
  have h0:z 0=0:=congrFun he 0
  have h1:z 1=0:=congrFun he 1
  fin_cases i <;> assumption

theorem radical_two_top_at_most_three (rho:Marking k X Y)
    (hK:KernelZero rho)(hl:Covered rho)(hw:Module.finrank k Y=2):
    Module.finrank k X≤3:=by
  classical
  let b:=Module.finBasisOfFinrankEq k Y hw
  have hmixed:b 0+b 1≠0:=by intro he; have h:=congrArg (b.coord 0) he; simp at h
  obtain ⟨a,⟨x0,hx0⟩,ha⟩:=hl (b 0) (b.ne_zero 0)
  obtain ⟨b1,⟨x1,hx1⟩,hb⟩:=hl (b 1) (b.ne_zero 1)
  obtain ⟨c,⟨x2,hx2⟩,hc⟩:=hl (b 0+b 1) hmixed
  let f0:X→ₗ[k] k:=(b.coord 0).comp (rho a)
  let f1:X→ₗ[k] k:=(b.coord 1).comp (rho b1)
  let f2:X→ₗ[k] k:=(b.coord 0).comp (rho c)
  have e0 (x:X):rho a x=f0 x • b 0:=by obtain ⟨z,hz⟩:=ha x; rw [hz]; simp [f0,hz]
  have e1 (x:X):rho b1 x=f1 x • b 1:=by obtain ⟨z,hz⟩:=hb x; rw [hz]; simp [f1,hz]
  have e2 (x:X):rho c x=f2 x • (b 0+b 1):=by obtain ⟨z,hz⟩:=hc x; rw [hz]; simp [f2,hz]
  have f0one:f0 x0=1:=by simp [f0,hx0]
  have f1one:f1 x1=1:=by simp [f1,hx1]
  have f2one:f2 x2=1:=by simp [f2,hx2]
  by_cases hi:LinearIndependent k ![a,b1,c]
  · let L:X→ₗ[k] (Fin 3→k):=LinearMap.pi ![f0,f1,f2]
    have hinj:Function.Injective L:=by
      intro x y he
      apply sub_eq_zero.mp
      apply hK
      apply basis3_kills rho ![a,b1,c] hi
      have h0:f0 (x-y)=0:=by rw [map_sub]; exact sub_eq_zero.mpr (congrFun he 0)
      have h1:f1 (x-y)=0:=by rw [map_sub]; exact sub_eq_zero.mpr (congrFun he 1)
      have h2:f2 (x-y)=0:=by rw [map_sub]; exact sub_eq_zero.mpr (congrFun he 2)
      intro i
      fin_cases i
      · simpa [e0,h0]
      · simpa [e1,h1]
      · simpa [e2,h2]
    simpa using LinearMap.finrank_le_finrank_of_injective hinj
  · rw [Fintype.linearIndependent_iff] at hi
    push_neg at hi
    obtain ⟨z,hz,i,hzi⟩:=hi
    simp [Fin.sum_univ_three] at hz
    have r0 (x:X):z 0*f0 x+z 2*f2 x=0:=by
      have he:=congrArg (fun h:H k=>b.coord 0 (rho h x)) hz
      simpa [map_add,map_smul,smul_eq_mul,e0,e1,e2] using he
    have r1 (x:X):z 1*f1 x+z 2*f2 x=0:=by
      have he:=congrArg (fun h:H k=>b.coord 1 (rho h x)) hz
      simpa [map_add,map_smul,smul_eq_mul,e0,e1,e2] using he
    have h2:z 2≠0:=by
      intro h
      have h0:z 0=0:=by simpa [h,f0one] using r0 x0
      have h1:z 1=0:=by simpa [h,f1one] using r1 x1
      exact hzi (by fin_cases i <;> assumption)
    have h1:z 1≠0:=by intro h; exact h2 (by simpa [h,f2one] using r1 x2)
    have zero1 (x:X)(hx:f0 x=0):f1 x=0:=by
      have h0:f2 x=0:=(mul_eq_zero.mp (by simpa [hx] using r0 x)).resolve_left h2
      exact (mul_eq_zero.mp (by simpa [h0] using r1 x)).resolve_left h1
    have hpair:Function.Injective (comb2 a b1):=by
      intro x y he
      have h0:=congrArg (fun h:H k=>b.coord 0 (rho h x0)) he
      have h1:=congrArg (fun h:H k=>b.coord 1 (rho h x1)) he
      have h0':x 0=y 0:=by simpa [comb2,e0,e1,f0one] using h0
      have h1':x 1=y 1:=by simpa [comb2,e0,e1,f1one] using h1
      funext i; fin_cases i <;> assumption
    obtain ⟨g,hg⟩:=extend_basis a b1 hpair
    let L:X→ₗ[k] (k×Y):=f0.prod (rho g)
    have hinj:Function.Injective L:=by
      intro x y he
      apply sub_eq_zero.mp
      apply hK
      apply basis3_kills rho ![a,b1,g] hg
      have h0:f0 (x-y)=0:=by rw [map_sub]; exact sub_eq_zero.mpr (congrArg Prod.fst he)
      have h1':f1 (x-y)=0:=zero1 _ h0
      have h2':rho g (x-y)=0:=by rw [map_sub]; exact sub_eq_zero.mpr (congrArg Prod.snd he)
      intro i
      fin_cases i
      · simpa [e0,h0]
      · simpa [e1,h1']
      · exact h2'
    simpa [Module.finrank_prod,hw] using LinearMap.finrank_le_finrank_of_injective hinj

theorem all_admissible_dimensions (rho:Marking k X Y)(hi:Function.Injective rho)
    (hK:KernelZero rho)(hl:Covered rho):
    (Module.finrank k X=1∧Module.finrank k Y=3)∨
    (Module.finrank k X=2∧Module.finrank k Y=2)∨
    (Module.finrank k X=3∧Module.finrank k Y=2)∨
    (Module.finrank k X=3∧Module.finrank k Y=1):=by
  have hle:=line_coverage_radical_bound rho hl
  have hlo:=ambient_dim_lower rho hi
  have cases:Module.finrank k Y=1∨Module.finrank k Y=2∨Module.finrank k Y=3:=by
    have hp:0<Module.finrank k Y:=by
      by_contra hn
      have h0:Module.finrank k Y=0:=by omega
      simp [h0] at hlo
    omega
  rcases cases with hw|hw|hw
  · exact Or.inr (Or.inr (Or.inr ⟨radical_one_top_three rho hi hK hw,hw⟩))
  · have hup:=radical_two_top_at_most_three rho hK hl hw
    rw [hw] at hlo
    have h:Module.finrank k X=2∨Module.finrank k X=3:=by omega
    rcases h with hu|hu
    · exact Or.inr (Or.inl ⟨hu,hw⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨hu,hw⟩))
  · exact Or.inl ⟨radical_three_top_one rho hi hK hl hw,hw⟩

#print axioms radical_two_top_at_most_three
#print axioms all_admissible_dimensions
end P029.DimensionMiddle
