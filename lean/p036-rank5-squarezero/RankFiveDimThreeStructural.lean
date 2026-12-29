import RankFiveDimThreeCanonical

namespace RankFiveDimThreeStructural
open RankFiveGeneralBlock RankFiveAmbientRank
variable {K U W:Type*} [Field K] [AddCommGroup U] [Module K U]
  [AddCommGroup W] [Module K W]

def uIn : U→ₗ[K] Space K U W where
  toFun u:=(0,u,0)
  map_add' _ _:=by ext <;> simp
  map_smul' _ _:=by ext <;> simp
def wIn : W→ₗ[K] Space K U W where
  toFun w:=(0,0,w)
  map_add' _ _:=by ext <;> simp
  map_smul' _ _:=by ext <;> simp
def pu : Space K U W→ₗ[K] U where
  toFun x:=x.2.1
  map_add' _ _:=rfl
  map_smul' _ _:=rfl
def pw : Space K U W→ₗ[K] W where
  toFun x:=x.2.2
  map_add' _ _:=rfl
  map_smul' _ _:=rfl

def data (m:Mul K (Space K U W)):Data K U W where
  a:=(m e e).2.1
  E:=pu.comp ((m e).comp uIn)
  d:=(m e e).2.2
  C:=pw.comp ((m e).comp uIn)
  B:=pw.comp ((m e).comp wIn)
  μ:={toFun u:=pw.comp ((m (uIn u)).comp uIn)
      map_add':=by intro x y; ext z; simp [map_add]
      map_smul':=by intro c x; ext z; simp [map_smul]}
  A:={toFun u:=pw.comp ((m (uIn u)).comp wIn)
      map_add':=by intro x y; ext z; simp [map_add]
      map_smul':=by intro c x; ext z; simp [map_smul]}

/-- Original structural assumptions in split vector coordinates: W
is e-stable, square-zero and contains the full weight-zero square. -/
structure Conditions (m:Mul K (Space K U W)) : Prop where
  comm:∀x y,m x y=m y x
  baric:Baric m weight
  stable:∀w,∃v,m e (wIn w)=wIn v
  nsquare:∀x y,weight x=0 → weight y=0 → ∃v,m x y=wIn v
  wsquare:∀v w,m (wIn v) (wIn w)=0
  gen:RankFiveCyclicPencil.Generated m
  rank:RankAtMostFive m weight

theorem decomposition (x:Space K U W) : x=x.1 • e+uIn x.2.1+wIn x.2.2 := by
  ext <;> simp [e,uIn,wIn,smul_eq_mul]

theorem actual_formula (m:Mul K (Space K U W)) (h:Conditions m)
    (x y:Space K U W) : m x y=formula (data m) x y := by
  let d:=data m
  have hweight:∀x y,(m x y).1=x.1*y.1:=h.baric
  have hee:m e e=(1,d.a,d.d) := by
    ext <;> simp [d,data,hweight,e]
  have heu (u:U):m e (uIn u)=(0,d.E u,d.C u) := by
    ext <;> simp [d,data,hweight,e,uIn,pu,pw]
  have hue (u:U):m (uIn u) e=(0,d.E u,d.C u) := by rw [h.comm,heu]
  have hew (w:W):m e (wIn w)=wIn (d.B w) := by
    obtain ⟨v,hv⟩:=h.stable w
    rw [hv]
    apply congrArg wIn
    change v=(m e (wIn w)).2.2
    rw [hv]; rfl
  have hwe (w:W):m (wIn w) e=wIn (d.B w) := by rw [h.comm,hew]
  have huu (u v:U):m (uIn u) (uIn v)=wIn (d.μ u v) := by
    obtain ⟨z,hz⟩:=h.nsquare (uIn u) (uIn v) (by rfl) (by rfl)
    rw [hz]
    simp [d,data,pw,hz,wIn]
  have huw (u:U) (w:W):m (uIn u) (wIn w)=wIn (d.A u w) := by
    obtain ⟨z,hz⟩:=h.nsquare (uIn u) (wIn w) (by rfl) (by rfl)
    rw [hz]
    apply congrArg wIn
    change z=(m (uIn u) (wIn w)).2.2
    rw [hz]; rfl
  have hwu (w:W) (u:U):m (wIn w) (uIn u)=wIn (d.A u w) := by rw [h.comm,huw]
  calc
    _=m (x.1 • e+uIn x.2.1+wIn x.2.2) (y.1 • e+uIn y.2.1+wIn y.2.2) := by
      rw [←decomposition x,←decomposition y]
    _=formula d x y := by
      simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,hee,heu,hue,hew,hwe,
        huu,huw,hwu,h.wsquare]
      rcases x with ⟨t,u,z⟩
      rcases y with ⟨s,v,w⟩
      ext
      · simp [formula,wIn,smul_eq_mul] <;> ring
      · simp [formula,wIn,smul_smul] <;> module
      · simp [formula,wIn,smul_smul] <;> module

/-- Genuine native canonical basis for every actual structurally
specified split algebra over algebraically closed field, dim W≤3. -/
theorem structural_genetic [IsAlgClosed K] [FiniteDimensional K U] [FiniteDimensional K W]
    (m:Mul K (Space K U W)) (h:Conditions m) (hd:Module.finrank K W≤3)
    (hTwo:(2:K)≠0) (hThree:(3:K)≠0) :
    RankFiveCanonical.CanonicalBasis m weight e :=
  RankFiveDimThreeCanonical.genetic_dim_three_canonical m (data m) (actual_formula m h)
    h.gen h.rank hd hTwo hThree

#print axioms actual_formula
#print axioms structural_genetic
end RankFiveDimThreeStructural
