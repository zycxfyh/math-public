import P10NativeChart
import P10NativeLocalAlgebra

/-! Actual original train-to-chart reduction on the independent
Q0Native 4.35 semantics. No assumed original cubic or operator identity
survives these lemmas. The separate 3-A/2-A word implication is not
claimed here. UNCOMPILED. -/
noncomputable section
namespace P10NativeTrainBridge
open Q0Native P10NativeChart RankFiveQ1IdempotentSourceQuartic RankFiveQ1IdempotentResonance
open scoped BigOperators
variable {K V:Type*}[Field K][AddCommGroup V][Module K V]
variable {m:Mul K V}{N p:V}{S:Submodule K V}
local notation "F" => Module.End K (K×S)
local notation "E'" => Module.End K S

theorem principal_diff(m:Mul K V)(x:V)(i:ℕ):
    pp m x (i+1)-pp m x i=((m x)^i) (m x x-x):=by
  induction i with
  | zero=>simp [pp]
  | succ i ih=>
    change m x (pp m x (i+1))-m x (pp m x i)=((m x)^(i+1)) (m x x-x)
    rw [←map_sub,ih,pow_succ',Module.End.mul_apply]

theorem pair_pow(c:Chart m N p S)(hcomm:∀x y,m x y=m y x)
    (hWW:∀x∈S,∀y∈S,m x y=0)(u:K)(y:S)(t:K×S)(i:ℕ):
    ((m (point p N S u y))^i) (injN N S t)=injN N S (((block c u y)^i) t):=by
  induction i with
  | zero=>simp
  | succ i ih=>
    rw [pow_succ',pow_succ',Module.End.mul_apply,Module.End.mul_apply,ih,
      multiply_chart c hcomm hWW]

def Cubic(c:Chart m N p S)(c2 c1 c0:K):Prop:=
  ∀u:K,∀y:S,
    let L:=block c u y
    let δ:=defect c u y
    (L^3) δ+c2 • (L^2) δ+c1 • L δ+c0 • δ=0

theorem actual_cubic (ω:V→ₗ[K]K)(E:V)(h:Conditions m ω E N S)
    (hp:ω p=1)(hpp:m p p=p)(c:Chart m N p S):
    ∃c2 c1 c0:K,Cubic c c2 c1 c0:=by
  obtain ⟨c2,c1,c0,hc⟩:=cubic_differences m ω p hp hpp (rank_pad m ω h.rank)
  refine ⟨c2,c1,c0,?_⟩
  intro u y
  let x:=point p N S u y
  have hx:ω x=1:=point_weight ω E N S h.split p hp u y
  have hh:=hc x hx
  have hd:m x x-x=injN N S (defect c u y):=defect_chart c hpp h.comm h.Wsquare u y
  rw [principal_diff m x 3,principal_diff m x 2,principal_diff m x 1,
    principal_diff m x 0,hd,
    pair_pow c h.comm h.Wsquare u y (defect c u y) 3,
    pair_pow c h.comm h.Wsquare u y (defect c u y) 2,
    pair_pow c h.comm h.Wsquare u y (defect c u y) 1,
    pair_pow c h.comm h.Wsquare u y (defect c u y) 0] at hh
  apply injN_injective N S h.split.n_not
  simpa [map_add,map_smul,map_zero,pow_one,pow_zero,Module.End.one_apply] using hh

theorem root_scalar(c:Chart m N p S)(c2 c1 c0:K)(hc:Cubic c c2 c1 c0)
    (hq:2*c.ε≠1):c.ε^3+c2*c.ε^2+c1*c.ε+c0=0:=by
  have hh:=congrArg Prod.fst (hc 1 0)
  simp [block,defect,pow_succ,Module.End.mul_apply,Module.End.one_apply,smul_eq_mul] at hh
  have hz:(2*c.ε-1)*(c.ε^3+c2*c.ε^2+c1*c.ε+c0)=0:=by linear_combination hh
  exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hq)

/-- The cubic split at ε on the actual block. The W component below is
exactly (M−εI)δ. -/
theorem split_lower(c:Chart m N p S)(c2 c1 c0:K)(hc:Cubic c c2 c1 c0)
    (hr:c.ε^3+c2*c.ε^2+c1*c.ε+c0=0)(u:K)(y:S):
    let δ:=defect c u y
    quad (D c u) (c2+c.ε) (c1+c.ε*(c2+c.ε))
      (δ.1 • col c u y+D c u δ.2-c.ε • δ.2)=0:=by
  let L:=block c u y
  let δ:=defect c u y
  let z:=δ.1 • col c u y+D c u δ.2-c.ε • δ.2
  have h0:c0=-(c.ε*(c1+c.ε*(c2+c.ε))) := by linear_combination hr
  have hLower:L δ-c.ε • δ=(0,z):=by
    apply Prod.ext
    · simp [L,block,smul_eq_mul]
    · rfl
  have hQ:quad L (c2+c.ε) (c1+c.ε*(c2+c.ε)) (L δ-c.ε • δ)=0:=by
    have hh:=hc u y
    change (L^3) δ+c2 • (L^2) δ+c1 • L δ+c0 • δ=0 at hh
    rw [h0] at hh
    simp [quad,pow_succ,Module.End.mul_apply,Module.End.one_apply,
      LinearMap.add_apply,LinearMap.smul_apply,map_add,map_sub,map_smul,
      smul_sub,smul_add,smul_smul] at hh ⊢
    linear_combination (norm:=module) hh
  rw [hLower] at hQ
  have hh:=congrArg Prod.snd hQ
  simpa [L,block,quad,pow_two,Module.End.mul_apply,Module.End.one_apply,
    LinearMap.add_apply,LinearMap.smul_apply,z] using hh

theorem actual_tail(c:Chart m N p S)(c2 c1 c0:K)(hc:Cubic c c2 c1 c0)
    (hTwo:(2:K)≠0):
    (c.T^3+c2 • c.T^2+c1 • c.T+c0 • (1:E'))*(c.T-(1/2:K) • 1)=0:=by
  apply LinearMap.ext
  intro y
  have hh:=congrArg Prod.snd (hc 0 y)
  have hhalf:(2:K)*(1/2)=1:=by field_simp [hTwo]
  let Q:E':=c.T^3+c2 • c.T^2+c1 • c.T+c0 • (1:E')
  have hZ:Q ((2:K) • c.T y-y)=0:=by
    simp [Q,defect,D,block,pow_succ,Module.End.mul_apply,Module.End.one_apply,
      LinearMap.add_apply,LinearMap.smul_apply,LinearMap.sub_apply,map_add,map_sub,
      map_smul,smul_add,smul_sub,smul_smul] at hh ⊢
    linear_combination (norm:=module) hh
  have hs:(2:K) • ((c.T-(1/2:K) • (1:E')) y)=(2:K) • c.T y-y:=by
    rw [LinearMap.sub_apply,LinearMap.smul_apply,Module.End.one_apply,smul_sub,smul_smul,hhalf,one_smul]
  change (Q*(c.T-(1/2:K) • 1)) y=(0:E') y
  rw [Module.End.mul_apply,LinearMap.zero_apply]
  have hz:(2:K) • Q ((c.T-(1/2:K) • (1:E')) y)=0:=by
    rw [←map_smul,hs,hZ]
  exact (smul_eq_zero.mp hz).resolve_left hTwo

theorem actual_source(c:Chart m N p S)(c2 c1 c0:K)(hc:Cubic c c2 c1 c0)
    (hr:c.ε^3+c2*c.ε^2+c1*c.ε+c0=0)(u:K)(hu:u≠0):
    sourceValue c.T c.A c.ε (c2+c.ε) (c1+c.ε*(c2+c.ε)) c.v c.w u=0:=by
  have hh:=split_lower c c2 c1 c0 hc hr u 0
  have h:u • sourceValue c.T c.A c.ε (c2+c.ε) (c1+c.ε*(c2+c.ε)) c.v c.w u=0:=by
    simp [sourceValue,defect,D,col,quad,pow_two,Module.End.mul_apply,
      Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,
      map_add,map_sub,map_smul,smul_add,smul_sub,smul_smul] at hh ⊢
    linear_combination (norm:=module) hh
  exact (smul_eq_zero.mp h).resolve_left hu

theorem actual_operator(c:Chart m N p S)(c2 c1 c0:K)(hc:Cubic c c2 c1 c0)
    (hr:c.ε^3+c2*c.ε^2+c1*c.ε+c0=0)(u:K):
    opValue c.T c.A c.ε (c2+c.ε) (c1+c.ε*(c2+c.ε)) u=0:=by
  apply LinearMap.ext
  intro y
  have ha:=split_lower c c2 c1 c0 hc hr u y
  have hb:=split_lower c c2 c1 c0 hc hr u 0
  simp [opValue,defect,D,col,quad,pow_two,Module.End.mul_apply,
    Module.End.one_apply,LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,
    map_add,map_sub,map_smul,smul_add,smul_sub,smul_smul] at ha hb ⊢
  linear_combination (norm:=module) ha-hb

#print axioms actual_cubic
#print axioms root_scalar
#print axioms split_lower
#print axioms actual_tail
#print axioms actual_source
#print axioms actual_operator
end P10NativeTrainBridge
