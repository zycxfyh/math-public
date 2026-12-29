import RankFiveQ1SharpFourDegree

noncomputable section
namespace RankFiveQ1SemisimpleCore
open RankFiveAffineRelation RankFiveInvariantTransfer RankFiveQ1RestrictedCoefficients
open RankFiveQ1DistinctProjection RankFiveQ1RestrictedAlternating RankFiveQ1QuotientSquare
variable {K W:Type*} [Field K] [AddCommGroup W] [Module K W]
local notation "E" => Module.End K W

structure Core (A B:E)(ε r s:K)(T:Pair B r s):Prop where
  expansion:∀x,crossLinear A B (-(r+s)) x=
    (r-s) • (T.P (A (T.P x))-T.Q (A (T.Q x)))
  XA:∀x,T.P (A (T.P (A x)))=0
  YA:∀x,T.Q (A (T.Q (A x)))=0
  CA:∀x,crossLinear A B (-(r+s)) (A x)=0
  CC:∀x,crossLinear A B (-(r+s)) (crossLinear A B (-(r+s)) x)=0
  commute:∀x,crossLinear A B (-(r+s)) (B x)=B (crossLinear A B (-(r+s)) x)
  first:∀x,crossLinear A B (-(r+s)) (A x+cross B ε x)=0
  second:∀x,A (A (A x+cross B ε x))=0

/-- True restricted coefficients supply a stronger relation valid even
when the root sum is not one. No generalized nil part is allowed here. -/
theorem core [Infinite K] [FiniteDimensional K W]
    (A B:E)(ε r s:K)(hrs:r≠s)
    (T:Pair B r s)(hP:∀x,quad B (-(r+s)) (r*s) x=0)
    (ha:Affine A B 1 ε (-(r+s)) (r*s))(hA:FourZero A):
    Core A B ε r s T := by
  let P:=T.P
  let Q:=T.Q
  let X:=P*A*P
  let Y:=Q*A*Q
  let C:=crossLinear A B (-(r+s))
  let δ:=r-s
  obtain ⟨hXA,hYA,_,_⟩:=restricted_alternating A B ε r s hrs T hP ha hA
  have hx(x:W):X (A x)=0:=congrArg (fun f:E=>f x) hXA
  have hy(x:W):Y (A x)=0:=congrArg (fun f:E=>f x) hYA
  have hC(x:W):C x=δ • (X x-Y x):=by
    have hPA:P (A x)=X x+(P*A*Q) x:=by
      change P (A x)=P (A (P x))+P (A (Q x)); rw [←map_add,←map_add,T.sum]
    have hQA:Q (A x)=(Q*A*P) x+Y x:=by
      change Q (A x)=Q (A (P x))+Q (A (Q x)); rw [←map_add,←map_add,T.sum]
    have hAP:A (P x)=X x+(Q*A*P) x:=by
      change A (P x)=P (A (P x))+Q (A (P x)); exact (T.sum _).symm
    have hAQ:A (Q x)=(P*A*Q) x+Y x:=by
      change A (Q x)=P (A (Q x))+Q (A (Q x)); exact (T.sum _).symm
    have hD:A x=X x+(P*A*Q) x+(Q*A*P) x+Y x:=by
      rw [←T.sum (A x),hPA,hQA]; abel
    change B (A x)+A (B x)+(-(r+s)) • A x=_
    have h1:B (A x)=r • (X x+(P*A*Q) x)+s • ((Q*A*P) x+Y x):=by rw [T.split (A x),hPA,hQA]
    have h2:A (B x)=r • (X x+(Q*A*P) x)+s • ((P*A*Q) x+Y x):=by rw [T.split x,map_add,map_smul,map_smul,hAP,hAQ]
    have h3:(-(r+s)) • A x=(-(r+s)) • (X x+(P*A*Q) x+(Q*A*P) x+Y x):=congrArg (fun y:W=>(-(r+s)) • y) hD
    rw [h1,h2,h3]; dsimp only [δ]; module
  have hCA(x:W):C (A x)=0:=by rw [hC,hx,hy,sub_zero,smul_zero]
  have hXP(x:W):X (P x)=X x:=by change P (A (P (P x)))=_;rw [T.PP];rfl
  have hYQ(x:W):Y (Q x)=Y x:=by change Q (A (Q (Q x)))=_;rw [T.QQ];rfl
  have hXX(x:W):X (X x)=0:=by change X (P (A (P x)))=0; rw [hXP,hx]
  have hYY(x:W):Y (Y x)=0:=by change Y (Q (A (Q x)))=0; rw [hYQ,hy]
  have hXY(x:W):X (Y x)=0:=by change P (A (P (Q (A (Q x)))))=0;rw [T.PQ,map_zero,map_zero]
  have hYX(x:W):Y (X x)=0:=by change Q (A (Q (P (A (P x)))))=0;rw [T.QP,map_zero,map_zero]
  have hCC(x:W):C (C x)=0:=by
    rw [hC (C x),hC x]
    simp only [map_smul,map_sub,hXX,hXY,hYX,hYY,sub_zero,smul_zero]
  have hXB(x:W):X (B x)=r • X x:=by
    change P (A (P (B x)))=_
    rw [T.PB,map_smul,map_smul];rfl
  have hYB(x:W):Y (B x)=s • Y x:=by
    change Q (A (Q (B x)))=_
    rw [T.QB,map_smul,map_smul];rfl
  have hBX(x:W):B (X x)=r • X x:=T.BP (A (P x))
  have hBY(x:W):B (Y x)=s • Y x:=T.BQ (A (Q x))
  have hCB(x:W):C (B x)=B (C x):=by rw [hC (B x),hC x,hXB,hYB,map_smul,map_sub,hBX,hBY]
  obtain ⟨h0,h2,_⟩:=restricted_coefficients A B ε (-(r+s)) (r*s) hP ha
  have hfirst(x:W):C (A x+cross B ε x)=0:=congrArg (fun f:E=>f x) h0
  have hlin:affineLinear A B=(2:K) • C+(2*(r+s-1)) • A:=by
    ext x
    simp [affineLinear,C,crossLinear,Module.End.mul_apply,LinearMap.add_apply,
      LinearMap.sub_apply,LinearMap.smul_apply,smul_add,smul_smul] <;> module
  have hsecond(x:W):A (A (A x+cross B ε x))=0:=by
    have hh:=congrArg (fun f:E=>f x) h2
    change C (affineLinear A B x)+A (A (A x+cross B ε x))=0 at hh
    rw [hlin,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.smul_apply,map_add,map_smul,map_smul,hCC,hCA,smul_zero,smul_zero,zero_add,zero_add] at hh
    exact hh
  exact ⟨hC,hx,hy,hCA,hCC,hCB,hfirst,hsecond⟩

theorem nonzero_root (A B:E)(ε r s:K)(hrs:r≠s)(T:Pair B r s)
    (H:Core A B ε r s T)(hn:(r-ε)*(2*r-1)≠0):
    (∀x,T.P (A (T.P x))=0) ∧ (∀x,A (A (T.P x))=0) := by
  let P:=T.P
  let Q:=T.Q
  let X:=P*A*P
  let Y:=Q*A*Q
  let C:=crossLinear A B (-(r+s))
  let δ:=r-s
  let c:K:=(r-ε)*(2*r-1)
  have hδ:δ≠0:=sub_ne_zero.mpr hrs
  have hroot(x:W):cross B ε (P x)=c • P x:=cross_eigen B ε r (P x) (T.BP x)
  have hc(x:W):C (P x)=δ • X x:=by
    rw [show C (P x)=δ • (P (A (P (P x)))-Q (A (Q (P x)))) from H.expansion _,
      T.PP,T.QP,map_zero,map_zero,sub_zero];rfl
  have hX0(x:W):X x=0:=by
    have hh:=H.first (P x)
    change C (A (P x)+cross B ε (P x))=0 at hh
    rw [map_add,H.CA,hroot,map_smul,zero_add,hc] at hh
    exact (smul_eq_zero.mp ((smul_eq_zero.mp hh).resolve_left hn)).resolve_left hδ
  refine ⟨hX0,?_⟩
  intro x
  have hh:=H.second (P x)
  rw [hroot,map_add,map_add,map_smul,map_smul] at hh
  have hAp:P (A (P x))=0:=hX0 x
  have hfix:Q (A (P x))=A (P x):=by have h:=T.sum (A (P x)); rw [hAp,zero_add] at h; exact h
  have hhP:Q (A (A (P x)))=0:=by
    have h:=H.YA (P x)
    rw [hfix] at h
    exact h
  have h2P:P (A (A (P x)))=A (A (P x)):=by
    have h:=T.sum (A (A (P x))); rw [hhP,add_zero] at h; exact h
  have h3P:P (A (A (A (P x))))=0:=by
    have h:=hX0 (A (A (P x)))
    change P (A (P (A (A (P x)))))=0 at h
    rw [h2P] at h; exact h
  have hp:=congrArg P hh
  rw [map_add,map_smul,map_zero,h3P,h2P,zero_add] at hp
  exact (smul_eq_zero.mp hp).resolve_left hn

def swap (B:E)(r s:K)(T:Pair B r s):Pair B s r:=
  ⟨T.Q,T.P,fun x=>by rw [add_comm,T.sum],fun x=>by rw [add_comm,T.split],
    T.QQ,T.QP,T.PQ,T.PP,T.BQ,T.BP,T.QB,T.PB⟩

theorem swap_core (A B:E)(ε r s:K)(T:Pair B r s)(H:Core A B ε r s T):
    Core A B ε s r (swap B r s T):=by
  refine ⟨?_,H.YA,H.XA,?_,?_,?_,?_,H.second⟩
  · intro x
    have hh:=H.expansion x
    change crossLinear A B (-(s+r)) x=(s-r) • (T.Q (A (T.Q x))-T.P (A (T.P x)))
    rw [add_comm s r,hh]
    module
  · simpa only [add_comm s r] using H.CA
  · simpa only [add_comm s r] using H.CC
  · simpa only [add_comm s r] using H.commute
  · simpa only [add_comm s r] using H.first

theorem cube_zero (A B:E)(ε r s:K)(hrs:r≠s)(T:Pair B r s)(H:Core A B ε r s T):
    ∀x,A (A (A x))=0 := by
  have hp(x:W):A (A (A (T.P x)))=0:=by
    by_cases h:(r-ε)*(2*r-1)=0
    · have hh:=H.second (T.P x)
      rw [cross_eigen B ε r _ (T.BP x),h,zero_smul,add_zero] at hh
      exact hh
    · rw [(nonzero_root A B ε r s hrs T H h).2 x,map_zero]
  have hq(x:W):A (A (A (T.Q x)))=0:=by
    by_cases h:(s-ε)*(2*s-1)=0
    · have hh:=H.second (T.Q x)
      rw [cross_eigen B ε s _ (T.BQ x),h,zero_smul,add_zero] at hh
      exact hh
    · have hh:=nonzero_root A B ε s r hrs.symm (swap B r s T) (swap_core A B ε r s T H) h
      have he:A (A (T.Q x))=0:=hh.2 x
      rw [← show A (A (A (T.Q x)))=A (A (A (T.Q x))) from rfl]
      exact congrArg A he |>.trans (map_zero A)
  intro x
  rw [←T.sum x,map_add,map_add,map_add,hp,hq,add_zero]

#print axioms core
#print axioms nonzero_root
#print axioms swap_core
#print axioms cube_zero
end RankFiveQ1SemisimpleCore
