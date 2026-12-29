import RankFiveSharpThreeNormalize
import RankFivePlenaryBridge
import RankFiveJordanChain

noncomputable section
namespace RankFiveSharpThreeOrbit
open RankFiveBlockModel RankFiveRelationBridge RankFiveFullFlag
open RankFiveSharpThreeNormalize RankFiveSharpThreeLift RankFiveSharpThreeCore
variable {K W:Type*} [Field K] [AddCommGroup W] [Module K W]

def family (A:Module.End K W) : K →ₗ[K] Module.End K W where
  toFun t:=t • A
  map_add' x y:=add_smul x y A
  map_smul' c x:=by simp [smul_smul]

theorem family_flag (A B:Module.End K W) (h:HasFlag A B) :
    RankFiveFamilyFlag.HasFamilyFlag (family A) B := by
  obtain ⟨n,F,h0,ht,hs,hB,hA⟩:=h
  refine ⟨n,F,h0,ht,hs,hB,?_⟩
  intro u i hi x hx
  exact (F i).smul_mem u (hA i hi x hx)

/-- The actual regular T-orbit of a designated vector, not merely
an existential Jordan chain for some unrelated vector. -/
theorem orbit_basis [FiniteDimensional K W] (A:Module.End K W) (w:W)
    (h3:∀x,A (A (A x))=0) (hn:A (A w)≠0) (hd:Module.finrank K W=3) :
    ∃b:Module.Basis (Fin 3) K W,
      b 0=w ∧ b 1=A w ∧ b 2=A (A w) := by
  let v:Fin 3→W:=![w,A w,A (A w)]
  have hv:LinearIndependent K v := by
    apply Fintype.linearIndependent_iff.mpr
    intro g hg
    have hh:g 0 • w+g 1 • A w+g 2 • A (A w)=0 := by
      simpa [v,Fin.sum_univ_succ,add_assoc] using hg
    have hh2:=congrArg (fun x=>A (A x)) hh
    have hh4:A (A (A (A w)))=0:=by rw [h3]
    have h0:g 0=0 := by
      have h0:g 0 • A (A w)=0 := by simpa [map_add,map_smul,h3,hh4] using hh2
      exact (smul_eq_zero.mp h0).resolve_right hn
    have hh1:=congrArg A hh
    have h1:g 1=0 := by
      have h1:g 1 • A (A w)=0 := by simpa [map_add,map_smul,h3,h0] using hh1
      exact (smul_eq_zero.mp h1).resolve_right hn
    have h2:g 2=0 := by
      have h2:g 2 • A (A w)=0 := by simpa [h0,h1] using hh
      exact (smul_eq_zero.mp h2).resolve_right hn
    intro i; fin_cases i <;> assumption
  have heq:Fintype.card (Fin 3)=Module.finrank K W:=by simp [hd]
  let b:=basisOfLinearIndependentOfCardEqFinrank hv heq
  have hb:(b:Fin 3→W)=v:=coe_basisOfLinearIndependentOfCardEqFinrank hv heq
  exact ⟨b,congrFun hb 0,congrFun hb 1,congrFun hb 2⟩

/-- The regular A flag is unique: in any simultaneous ascending flag
basis the two adjacent coefficients and top coordinate of w are
nonzero; B therefore preserves ker A and ker A². -/
theorem regular_kernel_stable [FiniteDimensional K W]
    (A B:Module.End K W) (w:W) (hd:Module.finrank K W=3)
    (hf:HasFlag A B) (hn:A (A w)≠0):
    (∀x,A x=0→A (B x)=0)∧(∀x,A (A x)=0→A (A (B x))=0) := by
  obtain ⟨n,b,hn',hB,hA⟩:=RankFivePlenaryBridge.flag_basis (family A) B (family_flag A B hf)
  have hc:n=3:=hn'.symm.trans hd
  clear hn'
  subst n
  have ha(i j:Fin 3)(h:j ≤ i):b.repr (A (b j)) i=0 := by
    simpa [family] using hA (1:K) i j h
  let a:=b.repr (A (b 1)) 0
  let c:=b.repr (A (b 2)) 1
  let t:=b.repr (A (b 2)) 0
  have A0(x:W):b.repr (A x) 0=a*b.repr x 1+t*b.repr x 2:=by
    rw [RankFivePlenaryBridge.lin_coord b b A x 0]
    simp [Fin.sum_univ_succ,ha 0 0 (by decide),a,t]
  have A1(x:W):b.repr (A x) 1=c*b.repr x 2:=by
    rw [RankFivePlenaryBridge.lin_coord b b A x 1]
    simp [Fin.sum_univ_succ,ha 1 0 (by decide),ha 1 1 (by decide),c]
  have A2(x:W):b.repr (A x) 2=0:=by
    rw [RankFivePlenaryBridge.lin_coord b b A x 2]
    simp [Fin.sum_univ_succ,ha 2 0 (by decide),ha 2 1 (by decide),ha 2 2 (by decide)]
  have A20(x:W):b.repr (A (A x)) 0=a*c*b.repr x 2:=by rw [A0,A1,A2,mul_zero,add_zero,mul_assoc]
  have A21(x:W):b.repr (A (A x)) 1=0:=by rw [A1,A2,mul_zero]
  have A22(x:W):b.repr (A (A x)) 2=0:=A2 _
  have hprod:a*c≠0 := by
    intro hz; apply hn; apply b.repr.injective
    ext i; fin_cases i <;> simp [A20,A21,A22,hz]
  have ha0:a≠0:=fun hz=>hprod (by rw [hz,zero_mul])
  have hc0:c≠0:=fun hz=>hprod (by rw [hz,mul_zero])
  have B2(x:W)(hx:b.repr x 2=0):b.repr (B x) 2=0:=by
    rw [RankFivePlenaryBridge.lin_coord b b B x 2]
    simp [Fin.sum_univ_succ,hB 2 0 (by decide),hB 2 1 (by decide),hx]
  have B1(x:W)(hx1:b.repr x 1=0)(hx2:b.repr x 2=0):b.repr (B x) 1=0:=by
    rw [RankFivePlenaryBridge.lin_coord b b B x 1]
    simp [Fin.sum_univ_succ,hB 1 0 (by decide),hx1,hx2]
  constructor
  · intro x hx
    have hx2:b.repr x 2=0 := by
      apply (mul_eq_zero.mp (by rw [←A1,hx,map_zero]; rfl)).resolve_left hc0
    have hx1:b.repr x 1=0 := by
      apply (mul_eq_zero.mp (by
        have hh:=A0 x
        rw [hx,hx2,mul_zero,add_zero] at hh
        simpa using hh.symm)).resolve_left ha0
    apply b.repr.injective
    ext i; fin_cases i <;> simp [A0,A1,A2,B2 x hx2,B1 x hx1 hx2]
  · intro x hx
    have hx2:b.repr x 2=0:=by
      apply (mul_eq_zero.mp (by rw [←A20,hx]; simp)).resolve_left hprod
    apply b.repr.injective
    ext i; fin_cases i <;> simp [A20,A21,A22,B2 x hx2]

theorem transport_block {Z:Type*} [AddCommGroup Z] [Module K Z]
    (d:Data K W) (e:Data K Z) (f:W→ₗ[K] Z)
    (hf:Function.Injective f) (hs:Function.Surjective f)
    (ha:d.a=e.a) (hε:d.ε=e.ε) (hd0:f d.d0=e.d0) (hv:f d.v=e.v)
    (hw:f d.w0=e.w0) (hA:∀x,f (d.A x)=e.A (f x))
    (hB:∀x,f (d.B x)=e.B (f x)) (q2 q1 q0:K)
    (hc:CubicRelation d q2 q1 q0) : CubicRelation e q2 q1 q0 := by
  intro β w
  obtain ⟨u,rfl⟩:=hs w
  let F:(K×W)→ₗ[K](K×Z):=(LinearMap.id:K→ₗ[K]K).prodMap f
  have hd:F (defect d β u)=defect e β (f u) := by
    ext <;> simp [F,defect,RankFiveBlockModel.alpha,defectY,baseY,RankFiveBlockModel.D,ha,hε,hd0,hv,hw,hA,hB,map_add,map_smul,map_sub]
  have hs'(x:K×W):F (stepL d β u x)=stepL e β (f u) (F x) := by
    ext <;> simp [F,stepL_apply,step,col,RankFiveBlockModel.D,ha,hε,hd0,hv,hw,hA,hB,map_add,map_smul,map_sub]
  have hh:=congrArg F (hc β u)
  simpa only [map_add,map_smul,map_zero,hs',hd] using hh

#print axioms orbit_basis
#print axioms regular_kernel_stable
#print axioms transport_block
end RankFiveSharpThreeOrbit
