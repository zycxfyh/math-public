import RankFiveQ1MinDistinctGate

noncomputable section
namespace RankFiveQ1MinDistinctPaths
open RankFiveQ1DoubleWord
open RankFiveQ1GeneralizedProjection RankFiveQ1MinDistinctGate
variable {K W:Type*}[Field K][AddCommGroup W][Module K W]
local notation "E" => Module.End K W

/-- Root path closure for the one-dimensional other-root frame, when
the scalar source equations have been solved. All span coefficients
are witnesses from native linear algebra, not enumerated tables. -/
theorem one_dim_paths  (A B:E)(r s:K)(T:Projections B r s)
     (hJJ:T.J*T.J=0)(hJA:∀x,T.J (A x)=0)
     (w t p z:W)(β c a d γ:K)
     (hPt:T.P t=t)(hQt:T.Q t=0)(hPp:T.P p=p)(hQp:T.Q p=0)
     (hPz:T.P z=0)(hQz:T.Q z=z)
     (hAt:A t=β • z)(hAp:A p=0)(hAz:A z=p)
     (hβ:β • p=0)(ha:a*β=0)(hc:c • p=0)
     (hspan:∀x,∃x1 x2 x3:K,A x=x1 • t+x2 • p+x3 • z)
     (hwr:A  (T.P w)=a • t+d • p+c • z)
     (hws:A  (T.Q w)=γ • p)
     (hJw:T.P  (T.J w)=-t)(hJq:T.Q (T.J w)=0):
     (∀l:List Bool,3≤l.count true→word A B l=0)∧
     (∀l:List Bool,2≤l.count true→word A B l w=0):=by
  apply lift_gates A B r s T hJJ hJA w
  · intro i j x
    obtain ⟨x1,x2,x3,hh⟩:=hspan x
    cases i <;> cases j <;>
      simp [hh,map_add,map_smul,hPt,hQt,hPp,hQp,hPz,hQz,hAt,hAp,hAz,smul_smul,←smul_smul,hβ]
  · intro i j
    cases i <;> cases j <;>
      simp [hwr,hws,map_add,map_smul,hPt,hQt,hPp,hQp,hPz,hQz,hAt,hAp,hAz,smul_smul,ha,hc]
  · intro i j
    cases i <;> cases j <;>
      simp [hJw,hJq,map_neg,map_add,map_smul,hPt,hQt,hPp,hQp,hPz,hQz,hAt,hAp,hAz,hβ]

/-- Root path closure for the 3+2 frame. The actual diagonal Y must
annihilate every Q-component of A's image, including the external
generalized root seed. -/
theorem two_dim_paths  (A B Y:E)(f:W→ₗ[K]K)(r s:K)(T:Projections B r s)
     (hJJ:T.J*T.J=0)(hJA:∀x,T.J  (A x)=0)
     (w t z2 c:W)(b:K)
     (hPt:T.P t=t)(hQt:T.Q t=0)
     (hPz:T.P z2=0)(hQz:T.Q z2=z2)
     (hPc:T.P c=0)(hQc:T.Q c=c)
     (hYp:∀x,T.P (Y x)=0)(hYq:∀x,T.Q (Y x)=Y x)(hYY:∀x,Y (Y x)=0)
     (hf2:f z2=0)(hy2:Y z2=0)
     (hAt:A t=z2)(hAq:∀y,T.Q y=y→A y=f y • t+Y y)
     (himage:∀x,∃k:K,∃y:W,T.P y=0∧T.Q y=y∧Y y=0∧f y • z2=0∧A x=k • t+y)
     (hwr:A  (T.P w)=b • t+c)(hfc:f c=0)(hyc:Y c=0)
     (hb:b • z2=0)(hfw:f  (T.Q w) • z2=0)(hfy:f  (Y (T.Q w))=0)
     (hJw:T.P (T.J w)=-t)(hJq:T.Q (T.J w)=0):
     (∀l:List Bool,3≤l.count true→word A B l=0)∧
     (∀l:List Bool,2≤l.count true→word A B l w=0):=by
  have hAz:A z2=0:=by rw [hAq _ hQz,hf2,hy2,zero_smul,zero_add]
  have hAc:A c=0:=by rw [hAq _ hQc,hfc,hyc,zero_smul,zero_add]
  have hqws:T.Q (T.Q w)=T.Q w:=congrArg  (fun f:E=>f w) T.QQ
  have hAws:A  (T.Q w)=f  (T.Q w) • t+Y (T.Q w):=hAq _ hqws
  have hAyw:A  (Y (T.Q w))=0:=by rw [hAq _  (hYq _),hfy,hYY,zero_smul,zero_add]
  apply lift_gates A B r s T hJJ hJA w
  · intro i j x
    obtain ⟨k,y,hyP,hyQ,hyY,hyf,ha⟩:=himage x
    have hay:A y=f y • t:=by rw [hAq _ hyQ,hyY,add_zero]
    cases i <;> cases j <;>
      simp [ha,map_add,map_smul,hPt,hQt,hyP,hyQ,hay,hAt,hPz,hQz,hAz,hyf]
  · intro i j
    cases i <;> cases j <;>
      simp [hwr,hAws,map_add,map_smul,hPt,hQt,hPc,hQc,hYp,hYq,hAt,hAc,hAyw,hb,hfw]
  · intro i j
    cases i <;> cases j <;>
      simp [hJw,hJq,map_neg,map_add,map_smul,hPt,hQt,hAt,hPz,hQz,hAz]

#print axioms one_dim_paths
#print axioms two_dim_paths
end RankFiveQ1MinDistinctPaths