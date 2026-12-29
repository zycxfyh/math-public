import P10NativeChart
import P10NativeFormalCancellation

/-! UNCOMPILED actual monogenic seed bridge for p-chart n=E−p.
No assumption that p generates or that auxiliary (v,w) alone is
sufficient. All words operate on the native original submodule. -/
noncomputable section
namespace P10NativeGuardGeneration
open Q0Native P10NativeChart P10NativeFormalCancellation
variable {K V:Type*}[Field K][AddCommGroup V][Module K V]

/-- A weight-one point congruent to the generator mod W cannot be an
idempotent, since then span(E)+W would be a proper subalgebra. -/
theorem lift_not_mem(m:Mul K V)(ω:V→ₗ[K]K)(E N p:V)(S:Submodule K V)
    (h:Conditions m ω E N S)(hp:ω p=1)(hpp:m p p=p):
    E-p∉S:=by
  intro hn
  let U:=Submodule.span K {E}⊔S
  have hS:S≤U:=le_sup_right
  have hL:Submodule.span K {E}≤U:=le_sup_left
  have he:E∈U:=hL (Submodule.subset_span (by simp))
  have hd:m E E-E∈S:=by
    let z:=E-p
    have hz:z∈S:=hn
    have hpz:m p z∈S:=by
      have he':m p z=m E z-m z z:=by
        have he0:p=E-z:=by dsimp [z];abel
        calc
          _=m (E-z) z:=congrArg (fun a=>m a z) he0
          _=_:=congrArg (fun f:Module.End K V=>f z) (map_sub m E z)
      rw [he',h.Wsquare z hz z hz,sub_zero]
      exact h.eStable z hz
    have he':m E E-E=(2:K) • m p z-z:=by
      have hz':E=p+z:=by dsimp [z];abel
      rw [hz']
      simp [map_add,LinearMap.add_apply,h.comm z p,h.Wsquare z hz z hz,hpp] <;> module
    rw [he'];exact S.sub_mem (S.smul_mem _ hpz) hz
  have hEE:m E E∈U:=by
    have hf:m E E=E+(m E E-E):=by abel
    rw [hf];exact U.add_mem he (hS hd)
  have hc:∀x∈U,∀y∈U,m x y∈U:=by
    intro x hx y hy
    obtain ⟨a,ha,z,hz,heq⟩:=Submodule.mem_sup.mp hx
    obtain ⟨b,hb,t,ht,heq'⟩:=Submodule.mem_sup.mp hy
    obtain ⟨α,rfl⟩:=Submodule.mem_span_singleton.mp ha
    obtain ⟨β,rfl⟩:=Submodule.mem_span_singleton.mp hb
    rw [←heq,←heq']
    simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_add,
      h.comm z E,h.Wsquare z hz t ht]
    exact U.add_mem (U.add_mem (U.smul_mem _ (U.smul_mem _ hEE))
      (U.smul_mem _ (hS (h.eStable z hz))))
      (U.add_mem (U.smul_mem _ (hS (h.eStable t ht))) U.zero_mem)
  have htop:=h.gen U he hc
  have hN:N∈U:=by rw [htop];exact Submodule.mem_top
  obtain ⟨a,ha,z,hz,heq⟩:=Submodule.mem_sup.mp hN
  obtain ⟨α,rfl⟩:=Submodule.mem_span_singleton.mp ha
  have hα:α=0:=by
    have hh:=congrArg ω heq
    simpa [map_add,map_smul,smul_eq_mul,h.split.weightE,h.split.weightN,
      show ω z=0 from h.split.Wker hz] using hh
  have heq':z=N:=by simpa [hα] using heq
  exact h.split.n_not (heq' ▸ hz)

/-- Exact change of the quotient lift; all other original hypotheses
are literally reused unchanged. -/
theorem normalize_lift(m:Mul K V)(ω:V→ₗ[K]K)(E N p:V)(S:Submodule K V)
    (h:Conditions m ω E N S)(hp:ω p=1)(hpp:m p p=p):
    Conditions m ω E (E-p) S:=by
  have hn:=lift_not_mem m ω E N p S h hp hpp
  obtain ⟨u,y,hpEq⟩:=point_exists ω E N S h.split E h.split.weightE p hp
  have he:E-p=(-u) • N-y.1:=by
    rw [hpEq];simp [point,injN];module
  have hu:u≠0:=by
    intro hz
    rw [hz,neg_zero,zero_smul,zero_sub] at he
    exact hn (he ▸ S.neg_mem y.2)
  have hLN:Submodule.span K {N}≤Submodule.span K {N}⊔S:=le_sup_left
  have hRN:S≤Submodule.span K {N}⊔S:=le_sup_right
  have hLE:Submodule.span K {E-p}≤Submodule.span K {E-p}⊔S:=le_sup_left
  have hRE:S≤Submodule.span K {E-p}⊔S:=le_sup_right
  have hspan:Submodule.span K {E-p}⊔S=Submodule.span K {N}⊔S:=by
    apply le_antisymm
    · apply sup_le _ le_sup_right
      apply Submodule.span_le.mpr
      intro x hx
      rw [Set.mem_singleton_iff.mp hx,he]
      apply Submodule.sub_mem
      · exact Submodule.smul_mem _ _ (hLN (Submodule.subset_span (by simp)))
      · exact hRN y.2
    · apply sup_le _ le_sup_right
      apply Submodule.span_le.mpr
      intro x hx
      rw [Set.mem_singleton_iff.mp hx]
      have hh:N=(-u)⁻¹ • ((E-p)+y.1):=by
        rw [he,sub_add_cancel,smul_smul,inv_mul_cancel₀ (neg_ne_zero.mpr hu),one_smul]
      rw [hh]
      exact Submodule.smul_mem _ _ (Submodule.add_mem _
        (hLE (Submodule.subset_span (by simp))) (hRE y.2))
  refine ⟨⟨h.split.weightE,by simp [map_sub,h.split.weightE,hp],h.split.Wker,hn,?_⟩,
    h.comm,h.baric,h.eStable,h.Nsquare,h.Wsquare,h.gen,h.rank⟩
  rw [hspan,h.split.spanN]

variable {m:Mul K V}{E N p:V}{S:Submodule K V}
local notation "F"=>Module.End K S

def seedV(c:Chart m N p S):S:=
  (2:K) • c.T c.v-c.v+(c.T c.w+(c.ε-1) • c.w)+(2:K) • c.A c.v+c.A c.w
def seedW(c:Chart m N p S):S:=
  (2*c.ε-1)^2 • c.w+(4*(2*c.ε-1)) • c.A c.v+(2*(2*c.ε-1)) • c.A c.w

theorem actual_g(c:Chart m N p S)(hEq:E=p+N)
    (hpp:m p p=p)(hc:∀x y,m x y=m y x):
    m E E-E=(2*c.ε-1) • N+((2:K) • c.v+c.w).1:=by
  rw [hEq]
  simp [map_add,LinearMap.add_apply,hpp,hc N p,c.pn,c.nn] <;> module

theorem actual_seedV(c:Chart m N p S)(hEq:E=p+N)
    (hpp:m p p=p)(hc:∀x y,m x y=m y x)
    (hWW:∀x∈S,∀y∈S,m x y=0):
    m E (m E E-E)-c.ε • (m E E-E)=(seedV c).1:=by
  rw [actual_g c hEq hpp hc,hEq]
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_add,smul_smul]
  simp [seedV,c.pn,c.nn,c.actionA,c.actionT] <;> module

theorem actual_seedW(c:Chart m N p S)(hEq:E=p+N)
    (hpp:m p p=p)(hc:∀x y,m x y=m y x)
    (hWW:∀x∈S,∀y∈S,m x y=0):
    m (m E E-E) (m E E-E)=(seedW c).1:=by
  rw [actual_g c hEq hpp hc]
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_add,smul_smul]
  rw [hc ((2:K) • c.v+c.w).1 N,hWW _ ((2:K) • c.v+c.w).2 _ ((2:K) • c.v+c.w).2]
  simp [seedW,c.nn,c.actionA,pow_two] <;> module

/-- Generation by normalized actual seeds; the proper closed-subspace
argument uses the original generator E, never the idempotent p. -/
theorem actual_generated(ω:V→ₗ[K]K)(h:Conditions m ω E N S)
    (hEq:E=p+N)(hp:ω p=1)(hpp:m p p=p)(c:Chart m N p S):
    Generated c.A c.T (seedV c) (seedW c):=by
  let g:=m E E-E
  let d:=2*c.ε-1
  have hd:d≠0:=sub_ne_zero.mpr (nonunit m ω E N S h p hp hpp c)
  have hg:g=d • N+((2:K) • c.v+c.w).1:=actual_g c hEq hpp h.comm
  have hgw:ω g=0:=by
    dsimp only [g]
    rw [map_sub,h.baric E E,h.split.weightE,mul_one,sub_self]
  have hgv:m E g=c.ε • g+(seedV c).1:=by
    have hh:=actual_seedV c hEq hpp h.comm h.Wsquare
    dsimp [g]
    linear_combination (norm:=module) hh
  have hwg:m g g=(seedW c).1:=actual_seedW c hEq hpp h.comm h.Wsquare
  intro L hv hw hA hT
  let U:Submodule K V:=
    {carrier:={x|∃a b:K,∃z:S,z∈L∧x=a • E+b • g+z.1}
     zero_mem':=⟨0,0,0,L.zero_mem,by simp⟩
     add_mem':=by
       rintro x y ⟨a,b,z,hz,rfl⟩ ⟨a',b',z',hz',rfl⟩
       exact ⟨a+a',b+b',z+z',L.add_mem hz hz',by simp [add_smul];abel⟩
     smul_mem':=by
       rintro a x ⟨b,c,z,hz,rfl⟩
       exact ⟨a*b,a*c,a • z,L.smul_mem _ hz,by simp [smul_add,smul_smul]⟩}
  have he:E∈U:=⟨1,0,0,L.zero_mem,by simp⟩
  have hmulE(z:S):m E z.1=(c.T z+c.A z).1:=by
    rw [hEq];simp [map_add,LinearMap.add_apply,c.actionT,c.actionA]
  have hmulg(z:S):m g z.1=(d • c.A z).1:=by
    rw [hg,map_add,LinearMap.add_apply,map_smul,LinearMap.smul_apply,←c.actionA,
      h.Wsquare _ ((2:K) • c.v+c.w).2 _ z.2,add_zero] <;> rfl
  have hEE:m E E=E+g:=by dsimp [g];abel
  have hc:∀x∈U,∀y∈U,m x y∈U:=by
    rintro x ⟨a,b,z,hz,rfl⟩ y ⟨a',b',z',hz',rfl⟩
    let t:S:=(a*b'+b*a') • seedV c+(b*b') • seedW c+
      a • (c.T z'+c.A z')+a' • (c.T z+c.A z)+
      (b*d) • c.A z'+(b'*d) • c.A z
    have ht:t∈L:=by
      dsimp [t]
      exact L.add_mem (L.add_mem (L.add_mem (L.add_mem (L.add_mem
        (L.smul_mem _ hv) (L.smul_mem _ hw))
        (L.smul_mem _ (L.add_mem (hT _ hz') (hA _ hz'))))
        (L.smul_mem _ (L.add_mem (hT _ hz) (hA _ hz))))
        (L.smul_mem _ (hA _ hz'))) (L.smul_mem _ (hA _ hz))
    refine ⟨a*a',a*a'+(a*b'+b*a')*c.ε,t,ht,?_⟩
    simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_add,smul_smul]
    rw [hEE,h.comm g E,hgv,hwg,h.comm z.1 E,h.comm z.1 g,hmulE,hmulE,
      hmulg,hmulg,h.Wsquare z.1 z.2 z'.1 z'.2]
    dsimp [t]
    simp [smul_add,smul_smul] <;> module
  have hU:=h.gen U he hc
  apply top_unique
  intro z hz
  have hzu:z.1∈U:=by rw [hU];exact Submodule.mem_top
  obtain ⟨a,b,y,hy,heq⟩:=hzu
  have ha:a=0:=by
    have hh:=congrArg ω heq
    simpa [map_add,map_smul,smul_eq_mul,h.split.weightE,hgw,
      show ω z.1=0 from h.split.Wker z.2,show ω y.1=0 from h.split.Wker y.2] using hh.symm
  have hb:b=0:=by
    by_contra hbn
    have hzN:(b*d) • N∈S:=by
      have he':(b*d) • N=z.1-(b • ((2:K) • c.v+c.w).1+y.1):=by
        rw [ha,zero_smul,zero_add,hg] at heq
        rw [heq];simp [smul_add,smul_smul] <;> abel
      rw [he']
      exact S.sub_mem z.2 (S.add_mem (S.smul_mem _ ((2:K) • c.v+c.w).2) y.2)
    exact h.split.n_not ((S.smul_mem_iff (mul_ne_zero hbn hd)).mp hzN)
  have hyz:z=y:=Subtype.ext (by simpa [ha,hb] using heq)
  rw [hyz];exact hy

#print axioms lift_not_mem
#print axioms normalize_lift
#print axioms actual_generated
end P10NativeGuardGeneration
