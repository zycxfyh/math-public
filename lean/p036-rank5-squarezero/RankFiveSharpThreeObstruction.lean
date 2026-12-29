import RankFiveSharpThreeOrbit
import RankFiveGonshorFlag

noncomputable section
namespace RankFiveSharpThreeObstruction
open RankFiveBlockModel RankFiveRelationBridge RankFiveFullFlag
open RankFiveSharpThreeNormalize RankFiveSharpThreeLift RankFiveSharpThreeCore RankFiveSharpThreeOrbit
open RankFiveAmbientRank RankFiveAmbientCoordinates
variable {K W:Type*} [Field K] [AddCommGroup W] [Module K W]

theorem normalize_flag (d:Data K W) (h:HasFlag d.A d.B) :
    HasFlag (RankFiveSharpThreeNormalize.normalize d).A (RankFiveSharpThreeNormalize.normalize d).B := by
  obtain ⟨n,F,h0,ht,hs,hB,hA⟩:=h
  refine ⟨n,F,h0,ht,hs,hB,?_⟩
  intro i hi x hx
  exact (F i).smul_mem d.a (hA i hi x hx)

/-- The actual normalized table cannot have a regular orbit of w0.
The orbit basis forces shift A and lower B, and exact native
transport carries the original cubic contradiction. -/
theorem normalized_obstruction [Infinite K] [FiniteDimensional K W]
    (d:Data K W) (ha:d.a=1) (hd0:d.d0=0)
    (hCube:∀x,d.A (d.A (d.A x))=0) (hd:Module.finrank K W=3)
    (hf:HasFlag d.A d.B) (q2 q1 q0:K) (hc:CubicRelation d q2 q1 q0) :
    d.A (d.A d.w0)=0 := by
  by_contra hn
  obtain ⟨b,hb0,hb1,hb2⟩:=orbit_basis d.A d.w0 hCube hn hd
  obtain ⟨hker,hker2⟩:=regular_kernel_stable d.A d.B d.w0 hd hf hn
  let f:=b.equivFun.toLinearMap
  have hAb0:d.A (b 0)=b 1:=by rw [hb0,hb1]
  have hAb1:d.A (b 1)=b 2:=by rw [hb1,hb2]
  have hAb2:d.A (b 2)=0:=by rw [hb2,hCube]
  have hA(x:W):f (d.A x)=shift (f x) := by
    funext i
    change b.repr (d.A x) i=_
    rw [RankFivePlenaryBridge.lin_coord b b d.A x i]
    fin_cases i <;> simp [f,shift,hAb0,hAb1,hAb2,Fin.sum_univ_succ,Module.Basis.equivFun_apply]
  have hBA2:d.A (d.B (b 2))=0:=hker _ hAb2
  have hBA1:d.A (d.A (d.B (b 1)))=0:=hker2 _ (by rw [hAb1,hAb2])
  have hB20:f (d.B (b 2)) 0=0 := by
    have hh:=congrArg f hBA2
    rw [hA,map_zero] at hh
    exact congrFun hh 1
  have hB21:f (d.B (b 2)) 1=0 := by
    have hh:=congrArg f hBA2
    rw [hA,map_zero] at hh
    exact congrFun hh 2
  have hB10:f (d.B (b 1)) 0=0 := by
    have hh:=congrArg f hBA1
    rw [hA,hA,map_zero] at hh
    exact congrFun hh 2
  let p:Params K:={
    eps:=d.ε
    b1:=f (d.B (b 0)) 0
    b2:=f (d.B (b 1)) 1
    b3:=f (d.B (b 2)) 2
    l:=f (d.B (b 0)) 1
    m:=f (d.B (b 1)) 2
    t:=f (d.B (b 0)) 2
    a1:=f d.v 0
    a2:=f d.v 1
    a3:=f d.v 2 }
  have hB(x:W):f (d.B x)=lower p (f x) := by
    funext i
    change b.repr (d.B x) i=_
    rw [RankFivePlenaryBridge.lin_coord b b d.B x i]
    fin_cases i <;> simp [p,lower,f,Fin.sum_univ_succ,Module.Basis.equivFun_apply] <;>
      (try simp only [show b.repr (d.B (b 2)) 0=0 from hB20,
        show b.repr (d.B (b 2)) 1=0 from hB21,
        show b.repr (d.B (b 1)) 0=0 from hB10,zero_mul,add_zero]) <;> first | rfl | simp | ring
  have hv:f d.v=(native p).v:=by funext i; fin_cases i <;> rfl
  have hw:f d.w0=(native p).w0 := by
    rw [←hb0]
    funext i
    fin_cases i <;> simp [f,native,Module.Basis.equivFun_apply]
  have hnrel:CubicRelation (native p) q2 q1 q0 :=
    transport_block d (native p) f b.equivFun.injective b.equivFun.surjective
      ha rfl (by rw [hd0,map_zero]; rfl) hv hw hA hB q2 q1 q0 hc
  exact no_regular_normalized p ⟨q2,q1,q0,hnrel⟩

theorem square_obstruction [Infinite K] [FiniteDimensional K W]
    (d:Data K W) (ha:d.a≠0) (hCube:∀x,d.A (d.A (d.A x))=0)
    (hd:Module.finrank K W=3) (hf:HasFlag d.A d.B)
    (q2 q1 q0:K) (hc:CubicRelation d q2 q1 q0) :
    d.A (d.A d.w0)=0 := by
  by_contra hn
  let e:=RankFiveSharpThreeNormalize.normalize d
  have hE:∀x,e.A (e.A (e.A x))=0 := by
    intro x
    simp [e,RankFiveSharpThreeNormalize.normalize,LinearMap.smul_apply,map_smul,smul_smul,hCube]
  have he:=normalized_obstruction e rfl rfl hE hd (normalize_flag d hf)
    q2 q1 q0 (normalize_relation d ha q2 q1 q0 hc)
  exact normalized_square_nonzero d ha hCube hn he

/-- Actual q=1 multiplication table and true monogenic rank-five
relations, not a supplied matrix identity. Scope is the proven
algebraically closed setting; extension of original ground field
uses the already qualified base-field results separately. -/
theorem monogenic_dim_three_square [IsAlgClosed K] [FiniteDimensional K W]
    (m:Mul K (Space K W)) (d:Data K W) (ht:Table m d) (hg:Generated m)
    (hr:RankAtMostFive m weight) (hd:Module.finrank K W=3)
    (hTwo:(2:K)≠0) (hThree:(3:K)≠0) :
    d.A (d.A d.w0)=0 := by
  obtain ⟨hA,ha,b1,b0,hf⟩:=ambient_affine m d ht hg hTwo hr
  have hfour:d.A^4=0:=by
    ext x
    simpa [pow_succ,Module.End.mul_apply] using hA x
  have hthree:=RankFiveJordanChain.nil_four_to_three d.A hfour (by omega)
  have hCube(x:W):d.A (d.A (d.A x))=0:=by
    have hh:=congrArg (fun T:Module.End K W=>T x) hthree
    simpa [pow_succ,Module.End.mul_apply] using hh
  obtain ⟨q2,q1,q0,hc⟩:=train_cubic_relation m d ht (rank_pad m weight hr)
  exact square_obstruction d ha hCube hd
    (full_flag d.A d.B d.a d.ε b1 b0 ha hTwo hThree hA hf) q2 q1 q0 hc

#print axioms normalized_obstruction
#print axioms square_obstruction
#print axioms monogenic_dim_three_square
end RankFiveSharpThreeObstruction
