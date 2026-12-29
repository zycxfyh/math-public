import RankFiveDimThreeFlag
import RankFiveGonshorFlag

namespace RankFiveDimThreeGenetic
open RankFiveGeneralBlock RankFiveAmbientRank RankFiveDimThreeFlag
open RankFiveFamilyFlag RankFiveCyclicPencil RankFiveRankOneCore
open RankFiveSuttlesBridge RankFiveCubicCoefficient
open RankFiveFullFlag
variable {K U W:Type*} [Field K] [AddCommGroup U] [Module K U]
  [AddCommGroup W] [Module K W]

theorem quotient_Q_zero (d:Data K U W) (q2 q1 q0:K)
    (hc:CubicRelation d q2 q1 q0)
    (hspan:Submodule.span K {d.a,d.E d.a,d.E (d.E d.a)}=⊤) :
    Q d.E q2 q1 q0=0 := by
  let T:=Q d.E q2 q1 q0
  have ha:T d.a=0 := by
    simpa [T,Q,Module.End.mul_apply,Module.End.one_apply] using quotient_cubic d q2 q1 q0 hc
  have hcomm:∀v,T (d.E v)=d.E (T v) := by
    intro v
    simp [T,Q,Module.End.mul_apply,Module.End.one_apply,map_add,map_smul]
  have he:T (d.E d.a)=0 := by rw [hcomm,ha,map_zero]
  have hee:T (d.E (d.E d.a))=0 := by rw [hcomm,he,map_zero]
  have hk:Submodule.span K {d.a,d.E d.a,d.E (d.E d.a)}≤LinearMap.ker T := by
    apply Submodule.span_le.mpr
    intro x hx
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
    rcases hx with rfl|rfl|rfl
    · exact ha
    · exact he
    · exact hee
  rw [hspan] at hk
  ext v
  exact hk Submodule.mem_top

theorem quotient_flag [IsAlgClosed K] [FiniteDimensional K U]
    (d:Data K U W) (q2 q1 q0:K) (hc:CubicRelation d q2 q1 q0)
    (hspan:Submodule.span K {d.a,d.E d.a,d.E (d.E d.a)}=⊤) (hTwo:(2:K)≠0) :
    HasFamilyFlag (0:K →ₗ[K] Module.End K U) d.E := by
  have hQ:=quotient_Q_zero d q2 q1 q0 hc hspan
  apply rank_one_family_flag (0:Module.End K K) (0:K) d.E
    (0:K →ₗ[K] Module.End K U) q2 q1 q0 hTwo
  · intro u; simp
  · intro u; simp [deltaOp,hQ]
  · intro u; refine ⟨0,0,?_⟩; ext x; simp [rankOne]

def wL : W →ₗ[K] U×W where
  toFun w := (0,w)
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp
def pr : U×W →ₗ[K] U where
  toFun := Prod.fst
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
theorem wL_inj : Function.Injective (wL : W→ₗ[K] U×W) := by
  intro x y h; exact congrArg Prod.snd h
theorem nIn_inj : Function.Injective (nIn : U×W→ₗ[K] Space K U W) := by
  intro x y h; exact congrArg Prod.snd h

theorem wL_top : Submodule.map (wL : W →ₗ[K] U×W) ⊤=Submodule.comap pr ⊥ := by
  ext z
  constructor
  · rintro ⟨w,_,rfl⟩; change (0:U)∈(⊥:Submodule K U); simp
  · rintro hz
    have hz0:z.1=0 := by simpa [pr] using hz
    refine ⟨z.2,Submodule.mem_top,?_⟩
    exact Prod.ext hz0.symm rfl

theorem nIn_top : Submodule.map (nIn : U×W→ₗ[K] Space K U W) ⊤=LinearMap.ker weight := by
  ext z
  constructor
  · rintro ⟨x,_,rfl⟩; rfl
  · intro hz
    refine ⟨z.2,Submodule.mem_top,?_⟩
    exact Prod.ext (show weight z=0 from hz).symm rfl

theorem e_product (m:Mul K (Space K U W)) (d:Data K U W)
    (h:∀x y,m x y=formula d x y) (z:U×W) :
    m e (nIn z)=nIn (d.E z.1,d.C z.1+d.B z.2) := by
  rw [h]
  ext <;> simp [formula,e,nIn]

theorem n_product (m:Mul K (Space K U W)) (d:Data K U W)
    (h:∀x y,m x y=formula d x y) (x:Space K U W) (hx:x∈LinearMap.ker weight) (z:U×W) :
    m x (nIn z)=nIn (wL (K:=K) (U:=U) (d.μ x.2.1 z.1+d.A x.2.1 z.2+d.A z.1 x.2.2)) := by
  have hx0:x.1=0:=hx
  rw [h]
  ext <;> simp [formula,nIn,wL,hx0]

/-- Full native Gonshor ascending flag of the actual weight-zero ideal:
the W flag first, then the ordinary E-invariant quotient flag. -/
theorem combine_flags (m:Mul K (Space K U W)) (d:Data K U W)
    (h:∀x y,m x y=formula d x y) (hw:HasFamilyFlag d.A d.B)
    (hu:HasFamilyFlag (0:K →ₗ[K] Module.End K U) d.E) :
    RankFiveGonshorFlag.GeneticFlag m weight e := by
  obtain ⟨k,Fw,hw0,hwt,hws,hwB,hwA⟩:=hw
  obtain ⟨n,Fu,hu0,hut,hus,huE,_⟩:=hu
  let T:ℕ→Submodule K (U×W) :=
    fun i=>if i≤k then Submodule.map wL (Fw i) else (Fu (i-k)).comap pr
  have hT (i:ℕ) (hi:i≤k):T i=Submodule.map wL (Fw i):=if_pos hi
  have hTk:T k=(Fu 0).comap pr := by rw [hT k le_rfl,hwt,hu0,wL_top]
  have hTa (i:ℕ) (hi : k ≤ i):T i=(Fu (i-k)).comap pr := by
    by_cases he:i=k
    · subst i; simpa using hTk
    · exact if_neg (by omega)
  let F:ℕ→Submodule K (Space K U W):=fun i=>Submodule.map nIn (T i)
  refine ⟨rfl,k+n,F,?_,?_,?_,?_,?_⟩
  · simp [F,hT 0 (Nat.zero_le _),hw0,Submodule.map_bot]
  · change Submodule.map nIn (T (k+n))=LinearMap.ker weight
    rw [hTa (k+n) (by omega),show k+n-k=n by omega,hut,Submodule.comap_top,nIn_top]
  · intro i hi
    by_cases hik:i<k
    · obtain ⟨w,hw,he⟩:=hws i hik
      refine ⟨nIn (K:=K) (wL (K:=K) (U:=U) w),?_,?_⟩
      · intro hmem
        obtain ⟨z,hz,heq⟩:=hmem
        rw [hT i (by omega)] at hz
        obtain ⟨v,hv,he'⟩:=hz
        have hvw:w=v:=wL_inj ((nIn_inj heq).symm.trans he'.symm)
        exact hw (hvw.symm ▸ hv)
      · change Submodule.map nIn (T (i+1))=
          Submodule.map nIn (T i)⊔Submodule.span K {nIn (wL w)}
        rw [hT i (by omega),hT (i+1) (by omega),he,Submodule.map_sup,Submodule.map_span,
          Submodule.map_sup,Submodule.map_span]
        simp
    · have hle : k ≤ i:=by omega
      obtain ⟨u,hu,he⟩:=hus (i-k) (by omega)
      refine ⟨nIn (u,0),?_,?_⟩
      · intro hmem
        obtain ⟨z,hz,heq⟩:=hmem
        rw [hTa i hle] at hz
        have he':z=(u,0):=nIn_inj heq
        subst z
        exact hu hz
      · change Submodule.map nIn (T (i+1))=
          Submodule.map nIn (T i)⊔Submodule.span K {nIn (u,0)}
        rw [hTa i hle,hTa (i+1) (by omega),show i+1-k=i-k+1 by omega,he]
        have hh:pr (K:=K) (u,(0:W))=u:=rfl
        have hspan:=comap_span_step (pr:U×W →ₗ[K] U) (Fu (i-k)) (u,(0:W))
        rw [hh] at hspan
        rw [hspan,Submodule.map_sup,Submodule.map_span]
        simp
  · intro i hi x hx
    obtain ⟨z,hz,rfl⟩:=hx
    rw [e_product m d h]
    refine ⟨(d.E z.1,d.C z.1+d.B z.2),?_,rfl⟩
    by_cases hik:i≤k
    · rw [hT i hik] at hz ⊢
      obtain ⟨v,hv,rfl⟩:=hz
      refine ⟨d.B v,hwB i hik v hv,?_⟩
      simp [wL]
    · rw [hTa i (by omega)] at hz ⊢
      exact huE (i-k) (by omega) z.1 hz
  · intro i hi x hx y hy
    obtain ⟨z,hz,rfl⟩:=hy
    rw [n_product m d h x hx]
    refine ⟨wL (d.μ x.2.1 z.1+d.A x.2.1 z.2+d.A z.1 x.2.2),?_,rfl⟩
    by_cases hik:i<k
    · rw [hT (i+1) (by omega)] at hz
      rw [hT i (by omega)]
      obtain ⟨v,hv,rfl⟩:=hz
      refine ⟨d.A x.2.1 v,hwA x.2.1 i hik v hv,?_⟩
      simp [wL]
    · rw [hTa i (by omega)]
      change (0:U)∈Fu (i-k)
      exact Submodule.zero_mem _

/-- Genuine original rank-five genetic flag for native split
coordinates over the algebraic closure, dim W≤3. The arbitrary
ambient splitting and field-extension transport are separate. -/
theorem genetic_dim_three_closed [IsAlgClosed K] [FiniteDimensional K U]
    [FiniteDimensional K W]
    (m:Mul K (Space K U W)) (d:Data K U W)
    (h:∀x y,m x y=formula d x y) (hg:RankFiveCyclicPencil.Generated m)
    (hr:RankAtMostFive m weight) (hd:Module.finrank K W≤3)
    (hTwo:(2:K)≠0) (hThree:(3:K)≠0) :
    RankFiveGonshorFlag.GeneticFlag m weight e := by
  obtain ⟨q2,q1,q0,hc⟩:=train_cubic_relation m d h hr
  have hs:=cyclic_three m d h hg q2 q1 q0 hc
  exact combine_flags m d h (ambient_W_flag m d h hg hr hd hTwo hThree)
    (quotient_flag d q2 q1 q0 hc hs hTwo)

#print axioms quotient_Q_zero
#print axioms quotient_flag
#print axioms combine_flags
#print axioms genetic_dim_three_closed
end RankFiveDimThreeGenetic
