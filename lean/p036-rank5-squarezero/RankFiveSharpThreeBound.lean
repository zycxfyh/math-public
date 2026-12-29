import RankFiveSharpThreeObstruction
import RankFiveSharpThreeDegree

noncomputable section
namespace RankFiveSharpThreeBound
open RankFiveAmbientRank RankFiveAmbientCoordinates RankFiveBlockModel RankFiveFullFlag
open RankFivePlenaryDegree RankFivePlenaryBridge RankFiveSharpThreeObstruction RankFiveSharpThreeOrbit
variable {K W:Type*} [Field K] [AddCommGroup W] [Module K W]

def scalarCol (v:W) : K→ₗ[K] W where
  toFun t:=t • v
  map_add' x y:=add_smul x y v
  map_smul' c x:=by simp [smul_eq_mul,smul_smul]

def general (d:RankFiveBlockModel.Data K W) : RankFiveGeneralBlock.Data K K W where
  a:=d.a
  E:=d.ε • (LinearMap.id:Module.End K K)
  d:=d.d0
  C:=scalarCol d.v
  μ:=by
    refine {toFun:=fun u=>u • scalarCol d.w0,map_add':=?_,map_smul':=?_}
    · intro x y; exact add_smul x y _
    · intro c x; simp [smul_eq_mul,smul_smul]
  B:=d.B
  A:=family d.A

theorem general_formula (d:RankFiveBlockModel.Data K W) (x y:Space K W) :
    RankFiveAmbientCoordinates.formula d x y=RankFiveGeneralBlock.formula (general d) x y := by
  ext <;> simp [RankFiveAmbientCoordinates.formula,RankFiveGeneralBlock.formula,general,
    scalarCol,family,LinearMap.smul_apply,smul_eq_mul,smul_smul,add_smul,add_assoc] <;>
    first | ring | abel | module

/-- Use the already qualified actual W flag and the obstruction in the
original q=1 table. The only potential quadratic-to-linear chain of
length two is zero, so the degree-three budget applies to all iterates.
No positivity or zero-constant assumption is used. -/
theorem monogenic_dim_three_degree [IsAlgClosed K] [FiniteDimensional K W]
    (m:Mul K (Space K W)) (d:RankFiveBlockModel.Data K W) (ht:Table m d) (hg:Generated m)
    (hr:RankAtMostFive m weight) (hd:Module.finrank K W=3)
    (hTwo:(2:K)≠0) (hThree:(3:K)≠0) :
    ∃b:Module.Basis (Fin 3) K W,∃s:RankFivePlenaryDegree.Data K 1 3,
      (∀k,(∀i,((iterate s k).1 i).totalDegree≤3)∧
           (∀j,((iterate s k).2 j).totalDegree≤3)) ∧
      (∀u:K,∀w:W,∀k,
        evalState (fun _=>u) (b.equivFun w) (iterate s k)=
        encode (Module.Basis.singleton (Fin 1) K) b
          (plenary m (RankFiveGeneralBlock.xone u w) k).2) := by
  obtain ⟨hA,ha,p,q,hr'⟩:=ambient_affine m d ht hg hTwo hr
  have hf:=full_flag d.A d.B d.a d.ε p q ha hTwo hThree hA hr'
  have hzero:=monogenic_dim_three_square m d ht hg hr hd hTwo hThree
  obtain ⟨n,b,hn,hB,hL⟩:=flag_basis (family d.A) d.B (family_flag d.A d.B hf)
  have he:n=3:=hn.symm.trans hd
  clear hn
  subst n
  let bU:=Module.Basis.singleton (Fin 1) K
  let g:=general d
  let s:=system g bU b hB hL
  have htri(i j:Fin 3)(h:j ≤ i):b.repr (d.A (b j)) i=0:=by
    simpa [family] using hL (1:K) i j h
  have h1(x:W):b.repr (d.A x) 1=b.repr (d.A (b 2)) 1*b.repr x 2 := by
    rw [lin_coord b b d.A x 1]
    simp [Fin.sum_univ_succ,htri 1 0 (by decide),htri 1 1 (by decide)]
  have h2(x:W):b.repr (d.A x) 2=0 := by
    rw [lin_coord b b d.A x 2]
    simp [Fin.sum_univ_succ,htri 2 0 (by decide),htri 2 1 (by decide),htri 2 2 (by decide)]
  have h0(x:W):b.repr (d.A x) 0=b.repr (d.A (b 1)) 0*b.repr x 1+
      b.repr (d.A (b 2)) 0*b.repr x 2 := by
    rw [lin_coord b b d.A x 0]
    simp [Fin.sum_univ_succ,htri 0 0 (by decide)]
  have hp:b.repr (d.A (b 1)) 0*b.repr (d.A (b 2)) 1*b.repr d.w0 2=0 := by
    have hh:=h0 (d.A d.w0)
    rw [hzero,h1 d.w0,h2 d.w0,mul_zero,add_zero] at hh
    simpa [mul_assoc] using hh.symm
  have hchain:s.wμ 2 0 0*s.wA 1 0 2*s.wA 0 0 1=0 := by
    have hval:bU 0=1:=Module.Basis.singleton_apply (Fin 1) K 0
    have hμ:g.μ (bU 0) (bU 0)=d.w0 := by
      rw [hval]
      change (1:K) • ((1:K) • d.w0)=d.w0
      simp
    have hAct(x:W):g.A (bU 0) x=d.A x := by
      rw [hval]
      change (1:K) • d.A x=d.A x
      simp
    change b.repr (g.μ (bU 0) (bU 0)) 2*
      (2*b.repr (g.A (bU 0) (b 2)) 1)*(2*b.repr (g.A (bU 0) (b 1)) 0)=0
    rw [hμ,hAct,hAct]
    calc
      _=4*(b.repr (d.A (b 1)) 0*b.repr (d.A (b 2)) 1*b.repr d.w0 2):=by ring
      _=0:=by rw [hp,mul_zero]
  have hm:∀x y,m x y=RankFiveGeneralBlock.formula g x y:=fun x y=>
    (exact_product m d ht x y).trans (general_formula d x y)
  refine ⟨b,s,RankFiveSharpThreeDegree.missing_chain_degree_three s hchain,?_⟩
  intro u w k
  have hu:bU.equivFun u=(fun _=>u):=by funext i; simp [bU,Module.Basis.equivFun_apply]
  rw [←hu,eval_iterate,plenary_actual m g hm (u,w) k]
  exact (encode_iterate g bU b hB hL (u,w) k).symm

#print axioms general_formula
#print axioms monogenic_dim_three_degree
end RankFiveSharpThreeBound
