import Q0NativeUpper

/-! Actual p-chart semantic reduction in the independently verified 4.35
Q0Native literal original definitions. No old 4.38 .olean or prior
structural word proof is imported. This draft is UNCOMPILED. -/
noncomputable section
namespace P10NativeChart
open Q0Native
open scoped BigOperators
variable {K V:Type*}[Field K][AddCommGroup V][Module K V]

/-- Actual restriction of a given multiplication map to the native
submodule, not an assumed abstract W action. -/
def endOn(m:Mul K V)(S:Submodule K V)(x:V)(hs:∀y∈S,m x y∈S):Module.End K S where
  toFun y:=⟨m x y.1,hs y.1 y.2⟩
  map_add' y z:=Subtype.ext (map_add (m x) y.1 z.1)
  map_smul' c y:=Subtype.ext (map_smul (m x) c y.1)

structure Chart(m:Mul K V)(N p:V)(S:Submodule K V) where
  ε:K
  v:S
  w:S
  A:Module.End K S
  T:Module.End K S
  pn:m p N=ε • N+v.1
  nn:m N N=w.1
  actionA:∀y:S,(A y).1=m N y.1
  actionT:∀y:S,(T y).1=m p y.1

theorem chart_exists(m:Mul K V)(ω:V→ₗ[K]K)(E N:V)(S:Submodule K V)
    (h:Conditions m ω E N S)(p:V)(hp:ω p=1):Nonempty (Chart m N p S):=by
  have hN:N∈LinearMap.ker ω:=h.split.weightN
  have hPN:m p N∈LinearMap.ker ω:=by
    change ω (m p N)=0
    rw [h.baric,hp,h.split.weightN,mul_zero]
  rw [←h.split.spanN] at hPN
  obtain ⟨u,hU,v,hV,hEq⟩:=Submodule.mem_sup.mp hPN
  obtain ⟨ε,rfl⟩:=Submodule.mem_span_singleton.mp hU
  have hpE:p-E∈LinearMap.ker ω:=by
    change ω (p-E)=0
    rw [map_sub,hp,h.split.weightE,sub_self]
  have hA:∀y∈S,m N y∈S:=fun y hy=>h.Nsquare N hN y (h.split.Wker hy)
  have hT:∀y∈S,m p y∈S:=by
    intro y hy
    have he:m p y=m E y+m (p-E) y:=by simp [map_sub,LinearMap.sub_apply] <;> abel
    rw [he]
    exact S.add_mem (h.eStable y hy) (h.Nsquare (p-E) hpE y (h.split.Wker hy))
  exact ⟨⟨ε,⟨v,hV⟩,⟨m N N,h.Nsquare N hN N hN⟩,
    endOn m S N hA,endOn m S p hT,hEq.symm,rfl,fun _=>rfl,fun _=>rfl⟩⟩

def injN(N:V)(S:Submodule K V):K×S→ₗ[K]V where
  toFun t:=t.1 • N+t.2.1
  map_add' x y:=by simp [add_smul] <;> abel
  map_smul' c x:=by simp [smul_add,smul_smul]

theorem injN_injective(N:V)(S:Submodule K V)(hn:N∉S):Function.Injective (injN N S):=by
  have hz(t:K×S)(ht:injN N S t=0):t=0:=by
    rcases t with ⟨u,z⟩
    change u • N+z.1=0 at ht
    have hu:u=0:=by
      by_contra hne
      have hMem:u • N∈S:=by
        rw [eq_neg_of_add_eq_zero_left ht]
        exact S.neg_mem z.2
      exact hn ((S.smul_mem_iff hne).mp hMem)
    subst u
    have hZ:z=0:=Subtype.ext (by simpa using ht)
    subst z
    rfl
  intro x y he
  apply sub_eq_zero.mp
  apply hz
  rw [map_sub,he,sub_self]

def point(p N:V)(S:Submodule K V)(u:K)(y:S):V:=p+injN N S (u,y)

theorem point_weight(ω:V→ₗ[K]K)(E N:V)(S:Submodule K V)
    (h:Split ω E N S)(p:V)(hp:ω p=1)(u:K)(y:S):
    ω (point p N S u y)=1:=by
  have hz:ω y.1=0:=h.Wker y.2
  simp [point,injN,map_add,map_smul,hp,h.weightN,hz]

theorem point_exists(ω:V→ₗ[K]K)(E N:V)(S:Submodule K V)
    (h:Split ω E N S)(p:V)(hp:ω p=1)(x:V)(hx:ω x=1):
    ∃u:K,∃y:S,x=point p N S u y:=by
  have hxP:x-p∈LinearMap.ker ω:=by
    change ω (x-p)=0
    rw [map_sub,hx,hp,sub_self]
  rw [←h.spanN] at hxP
  obtain ⟨t,ht,w,hw,he⟩:=Submodule.mem_sup.mp hxP
  obtain ⟨u,rfl⟩:=Submodule.mem_span_singleton.mp ht
  refine ⟨u,⟨w,hw⟩,?_⟩
  change x=p+(u • N+w)
  rw [he]
  abel

variable {m:Mul K V}{N p:V}{S:Submodule K V}
def D(c:Chart m N p S)(u:K):Module.End K S:=c.T+u • c.A
def col(c:Chart m N p S)(u:K)(y:S):S:=c.v+u • c.w+c.A y
def block(c:Chart m N p S)(u:K)(y:S):Module.End K (K×S) where
  toFun t:=(c.ε*t.1,t.1 • col c u y+D c u t.2)
  map_add' x z:=by
    apply Prod.ext <;> simp [mul_add,add_smul,map_add] <;> module
  map_smul' a x:=by
    apply Prod.ext
    · simp [smul_eq_mul] <;> ring
    · simp [smul_eq_mul,smul_smul,map_smul,smul_add] <;> module

def defect(c:Chart m N p S)(u:K)(y:S):K×S:=
  ((2*c.ε-1)*u,(2*u) • c.v+u^2 • c.w+(2:K) • D c u y-y)

/-- Literal ambient multiplication restricted to the codimension-one
weight-zero chart. Every equality follows from the original products. -/
theorem multiply_chart(c:Chart m N p S)
    (hcomm:∀x y,m x y=m y x)(hWW:∀x∈S,∀y∈S,m x y=0)
    (u:K)(y:S)(t:K×S):
    m (point p N S u y) (injN N S t)=injN N S (block c u y t):=by
  change m (p+(u • N+y.1)) (t.1 • N+t.2.1)=
    (c.ε*t.1) • N+(t.1 • col c u y+D c u t.2).1
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply]
  rw [c.pn,c.nn,hcomm y.1 N,hWW y.1 y.2 t.2.1 t.2.2]
  simp [col,D,c.actionA,c.actionT,smul_add,add_smul,smul_smul] <;> module

/-- Actual principal defect of weight-one x in the idempotent chart. -/
theorem defect_chart(c:Chart m N p S)(hpp:m p p=p)
    (hcomm:∀x y,m x y=m y x)(hWW:∀x∈S,∀y∈S,m x y=0)(u:K)(y:S):
    m (point p N S u y) (point p N S u y)-point p N S u y=
      injN N S (defect c u y):=by
  change m (p+(u • N+y.1)) (p+(u • N+y.1))-(p+(u • N+y.1))=
    ((2*c.ε-1)*u) • N+((2*u) • c.v+u^2 • c.w+(2:K) • D c u y-y).1
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply]
  rw [hpp,hcomm N p,hcomm y.1 p,hcomm y.1 N,c.pn,c.nn,hWW y.1 y.2 y.1 y.2]
  simp [D,c.actionA,c.actionT,pow_two,smul_add,add_smul,smul_smul] <;> module

def chartStep(c:Chart m N p S)(u:K×S):K×S:=
  ((2*c.ε)*u.1,(2:K) • c.T u.2+(2*u.1) • c.A u.2+(2*u.1) • c.v+u.1^2 • c.w)

theorem square_chart(c:Chart m N p S)(hpp:m p p=p)
    (hcomm:∀x y,m x y=m y x)(hWW:∀x∈S,∀y∈S,m x y=0)(u:K×S):
    m (point p N S u.1 u.2) (point p N S u.1 u.2)=
      point p N S (chartStep c u).1 (chartStep c u).2:=by
  have hh:=defect_chart c hpp hcomm hWW u.1 u.2
  have he:point p N S (chartStep c u).1 (chartStep c u).2=
      point p N S u.1 u.2+injN N S (defect c u.1 u.2):=by
    simp [point,injN,chartStep,defect,D,smul_add,add_smul,smul_smul] <;> module
  rw [he,←hh]
  abel

/-- q=1 is impossible in the original genuinely monogenic case.
If q=1, E²−E lies in S, so span(E)+S is a proper multiplication-closed
subspace containing E, contradicting generation. -/
theorem nonunit(m:Mul K V)(ω:V→ₗ[K]K)(E N:V)(S:Submodule K V)
    (h:Conditions m ω E N S)(p:V)(hp:ω p=1)(hpp:m p p=p)(c:Chart m N p S):
    2*c.ε≠1:=by
  intro hq
  obtain ⟨u,y,hE⟩:=point_exists ω E N S h.split p hp E h.split.weightE
  have hd:m E E-E∈S:=by
    rw [hE,defect_chart c hpp h.comm h.Wsquare]
    simp [injN,defect,hq]
    exact S.sub_mem (S.add_mem (S.add_mem (S.smul_mem _ c.v.2) (S.smul_mem _ c.w.2)) (S.smul_mem _ (D c u y).2)) y.2
  let U:=Submodule.span K {E}⊔S
  have hS:S≤U:=le_sup_right
  have he:E∈U:=(show Submodule.span K {E}≤U from le_sup_left) (Submodule.subset_span (by simp))
  have hEE:m E E∈U:=by
    have hh: m E E=E+(m E E-E):=by abel
    rw [hh]
    exact U.add_mem he (hS hd)
  have hc:∀x∈U,∀y∈U,m x y∈U:=by
    intro x hx y hy
    obtain ⟨a,ha,s,hs,heq⟩:=Submodule.mem_sup.mp hx
    obtain ⟨b,hb,t,ht,heq'⟩:=Submodule.mem_sup.mp hy
    obtain ⟨α,rfl⟩:=Submodule.mem_span_singleton.mp ha
    obtain ⟨β,rfl⟩:=Submodule.mem_span_singleton.mp hb
    rw [←heq,←heq']
    simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_add,h.comm s E,h.Wsquare s hs t ht]
    exact U.add_mem (U.add_mem (U.smul_mem _ (U.smul_mem _ hEE))
      (U.smul_mem _ (hS (h.eStable s hs))))
      (U.add_mem (U.smul_mem _ (hS (h.eStable t ht))) U.zero_mem)
  have htop:=h.gen U he hc
  have hn:N∈U:=by rw [htop];exact Submodule.mem_top
  obtain ⟨a,ha,s,hs,heq⟩:=Submodule.mem_sup.mp hn
  obtain ⟨α,rfl⟩:=Submodule.mem_span_singleton.mp ha
  have hα:α=0:=by
    have hh:=congrArg ω heq
    simpa [map_add,map_smul,smul_eq_mul,h.split.weightE,h.split.weightN,
      show ω s=0 from h.split.Wker hs] using hh
  have heq':s=N:=by simpa [hα] using heq
  exact h.split.n_not (heq' ▸ hs)

/-- Native transport of the old original generator action to the actual
idempotent chart: T=B+βA. Thus the previous exact word theorem, once
qualified at this pin, can be consumed without changing its semantics. -/
theorem recenter_actions(ω:V→ₗ[K]K)(E:V)(h:Conditions m ω E N S)
    (hp:ω p=1)(c:Chart m N p S):
    let B:=endOn m S E h.eStable
    ∃β:K,c.T=B+β • c.A:=by
  obtain ⟨β,z,hpEq⟩:=point_exists ω E N S h.split E h.split.weightE p hp
  refine ⟨β,?_⟩
  apply LinearMap.ext
  intro y
  apply Subtype.ext
  change (c.T y).1=m E y.1+β • (c.A y).1
  rw [c.actionT,c.actionA,hpEq]
  simp [point,injN,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,
    h.Wsquare z.1 z.2 y.1 y.2]

#print axioms chart_exists
#print axioms multiply_chart
#print axioms defect_chart
#print axioms square_chart
#print axioms nonunit
#print axioms recenter_actions
end P10NativeChart
