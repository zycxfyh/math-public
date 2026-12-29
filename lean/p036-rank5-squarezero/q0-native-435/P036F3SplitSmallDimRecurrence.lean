import P036F3SplitSmallDimLinear
import P036F3SplitFullOriginal
/- Static new adapter only. The verified affine-fourth and chart
   semantical foundation is not copied or rebuilt. -/
noncomputable section
namespace P036F3SplitSmallDim
open Module Q0Native P10NativeChart
open P036F3PointwiseCert P036F3PointwiseSound P036F3PointwiseChart P036F3PointwiseOriginal
open P036F3SplitFull
open scoped BigOperators
variable {V:Type*}[AddCommGroup V][Module F V]
variable {m:Q0Native.Mul F V}{N p:V}{S:Submodule F V}

def tail(c:Chart m N p S)(u:F):S:=((CC c u)^3) (G c u 0)
def sb(c:Chart m N p S)(u:F):S:=-u • c.v+u^2 • c.w

theorem tail_zero(c:Chart m N p S)(he:c.ε=1):tail c 0=0:=by
  unfold tail
  rw [G_zero_formula c he]
  simp

theorem G_zero_step(c:Chart m N p S)(he:c.ε=1)(u:F):
    G c u 0=sb c (-u)-D c (-u) (sb c u):=by
  rw [G_zero_formula c he]
  simp [sb,neg_sq,map_add,map_sub,map_neg,map_smul] <;> module

theorem tail_flip(c:Chart m N p S)(he:c.ε=1)
    (h4:∀u:F,(CC c u)^4=0)(u:F):
    tail c (-u)= -D c u (tail c u):=by
  have hh:CC c (-u)*D c u=D c u*CC c u:=by
    simp only [CC,B,neg_neg]
    rw [sub_mul,mul_sub,one_mul,mul_one,mul_assoc]
  have hp (i:Nat):(CC c (-u))^i*D c u=D c u*(CC c u)^i:=by
    induction i with
    | zero=>simp
    | succ i ih=>
      calc
        _=CC c (-u)*((CC c (-u))^i*D c u):=by rw [pow_succ']; noncomm_ring
        _=CC c (-u)*(D c u*(CC c u)^i):=by rw [ih]
        _=(CC c (-u)*D c u)*(CC c u)^i:=by noncomm_ring
        _=(D c u*CC c u)*(CC c u)^i:=by rw [hh]
        _=_:=by rw [pow_succ']; noncomm_ring
  have hg:G c (-u) 0= -D c u (G c u 0)-CC c (-u) (sb c u):=by
    rw [G_zero_step c he (-u),G_zero_step c he u,neg_neg]
    simp [CC,B,map_add,map_sub,Module.End.mul_apply,Module.End.one_apply,
      LinearMap.sub_apply,neg_neg] <;> module
  have hz:((CC c (-u))^3) (CC c (-u) (sb c u))=0:=by
    change (((CC c (-u))^3)*CC c (-u)) (sb c u)=0
    rw [←pow_succ,show 3+1=4 by decide,h4,LinearMap.zero_apply]
  have hpa:=LinearMap.congr_fun (hp 3) (G c u 0)
  change ((CC c (-u))^3) (D c u (G c u 0))=
    D c u (((CC c u)^3) (G c u 0)) at hpa
  unfold tail
  rw [hg,map_sub,map_neg,hz,sub_zero,hpa]

/-- The actual pair-flip is stronger than a guessed spectral sign. If both
    tails are on one common line, their scalar must be nonzero unless both
    are zero. All nonzero scalars of F3 are self-inverse. -/
theorem line_scalar(c:Chart m N p S)(he:c.ε=1)
    (h4:∀u:F,(CC c u)^4=0)
    {K:Submodule F S}{L:Submodule F K}
    [FiniteDimensional F L](hd:finrank F L≤1)
    (hP:∃z:L,((z:K):S)=tail c 1)
    (hM:∃z:L,((z:K):S)=tail c (-1)):
    ∃s:F,∀u:F,tail c (-u)=s • tail c u:=by
  have h0:=tail_zero c he
  have hf:=tail_flip c he h4
  have hfM:tail c 1= -D c (-1) (tail c (-1)):=by
    simpa using hf (-1)
  by_cases hz:tail c 1=0
  · have hm:tail c (-1)=0:=by simpa [hz] using hf 1
    refine ⟨1,?_⟩
    intro u
    rcases field_cases u with hu|hu|hu <;> rw [hu] <;>
      simp [h0,hz,hm]
  · obtain ⟨zp,hzp⟩:=hP
    obtain ⟨zm,hzm⟩:=hM
    have hzp0:zp≠0:=by
      intro h
      apply hz
      rw [←hzp,h]
      rfl
    have hpos:0<finrank F L:=by
      by_contra! hzero
      have hbot:L=⊥:=Submodule.finrank_eq_zero.mp (by omega)
      have hpz:(zp:K)=0:=by simpa [hbot] using zp.property
      exact hzp0 (Subtype.ext hpz)
    obtain ⟨s,hs⟩:=exists_smul_eq_of_finrank_eq_one
      (show finrank F L=1 by omega) hzp0 zm
    have hs':s • tail c 1=tail c (-1):=by
      have hh:=congrArg (fun z:L=>((z:K):S)) hs
      change s • (((zp:K):S))=(((zm:K):S)) at hh
      rw [hzp,hzm] at hh
      exact hh
    have hne:s≠0:=by
      intro h
      apply hz
      have hn:tail c (-1)=0:=by simpa [h] using hs'.symm
      simpa [hn] using hfM
    have hsq:s*s=1:=by
      rcases field_cases s with hs0|hs1|hsn
      · exact (hne hs0).elim
      · rw [hs1]; decide
      · rw [hsn]; decide
    have hb:s • tail c (-1)=tail c 1:=by
      rw [←hs',smul_smul,hsq,one_smul]
    refine ⟨s,?_⟩
    intro u
    rcases field_cases u with hu|hu|hu
    · rw [hu,neg_zero,h0,smul_zero]
    · rw [hu];exact hs'.symm
    · rw [hu,neg_neg];exact hb.symm

theorem even_fourth_nil(c:Chart m N p S)(he:c.ε=1)
    (hpp:m p p=p)(hcomm:∀x y,m x y=m y x)
    (hWW:∀x∈S,∀y∈S,m x y=0)(hC4:∀u:F,(CC c u)^4=0)
    (u:F)(y:S):
    plenary m (point p N S u y) 8-(4:F) • plenary m (point p N S u y) 6+
      (6:F) • plenary m (point p N S u y) 4-(4:F) • plenary m (point p N S u y) 2+
      plenary m (point p N S u y) 0=S.subtype (tail c u):=by
  have h8:=plenary_even c he hpp hcomm hWW u y 4
  have h6:=plenary_even c he hpp hcomm hWW u y 3
  have h4e:=plenary_even c he hpp hcomm hWW u y 2
  have h2:=plenary_even c he hpp hcomm hWW u y 1
  have h0:=plenary_even c he hpp hcomm hWW u y 0
  change plenary m (point p N S u y) 8=point p N S u (ys c u y 4) at h8
  change plenary m (point p N S u y) 6=point p N S u (ys c u y 3) at h6
  change plenary m (point p N S u y) 4=point p N S u (ys c u y 2) at h4e
  change plenary m (point p N S u y) 2=point p N S u (ys c u y 1) at h2
  change plenary m (point p N S u y) 0=point p N S u (ys c u y 0) at h0
  rw [h8,h6,h4e,h2,h0]
  have ha:=P036F3SplitNine.affine_fourth (CC c u) (G c u 0) y
  have h4v:CC c u (CC c u (CC c u (CC c u y)))=0:=by
    simpa [pow_succ',Module.End.mul_apply,Module.End.one_apply] using LinearMap.congr_fun (hC4 u) y
  have h3d:CC c u (CC c u (CC c u (G c u 0)))=tail c u:=by
    simp [tail,pow_succ',Module.End.mul_apply,Module.End.one_apply]
  rw [h4v,h3d,zero_add] at ha
  have hb:ys c u y 4-(4:F) • ys c u y 3+(6:F) • ys c u y 2-(4:F) • ys c u y 1+
    ys c u y 0=tail c u:=by
    simp only [ys_affine c he]
    exact ha
  calc
    _=S.subtype (ys c u y 4-(4:F) • ys c u y 3+(6:F) • ys c u y 2-
      (4:F) • ys c u y 1+ys c u y 0):=by
      simp [point,injN,map_add,map_sub,map_smul] <;> module
    _=_:=by rw [hb]

def coeff9s(s:F):Nat→F
| 0=>-s | 1=>1 | 2=>4*s | 3=>-4 | 4=>-6*s
| 5=>6 | 6=>4*s | 7=>-4 | 8=>-s | _=>0

theorem literal_nine_from_flip
    (m:Q0Native.Mul F V)(ω:V→ₗ[F]F)(e N:V)(S:Submodule F V)
    (h:Conditions m ω e N S)(p:V)(hp:ω p=1)(hpp:m p p=p)
    (c:Chart m N p S)(he:c.ε=1)
    (hC4:∀u:F,(CC c u)^4=0)
    (s:F)(hs:∀u:F,tail c (-u)=s • tail c u):PlenaryAt m ω 9:=by
  refine ⟨coeff9s s,?_⟩
  intro x hx
  obtain ⟨u,y,rfl⟩:=point_exists ω e N S h.split p hp x hx
  have hEven:=even_fourth_nil c he hpp h.comm h.Wsquare hC4 u y
  have hOdd:=even_fourth_nil c he hpp h.comm h.Wsquare hC4 (-u) (chartStep c (u,y)).2
  have hc:=square_chart c hpp h.comm h.Wsquare (u,y)
  rw [step_first_neg c he] at hc
  rw [←hc] at hOdd
  simp only [plenary_shift,hs,map_smul] at hOdd
  norm_num [coeff9s,Finset.sum_range_succ] <;>
    linear_combination (norm:=module) hOdd-s • hEven

end P036F3SplitSmallDim
