import RankFiveSharpThreeCore
import RankFiveRelationBridge

noncomputable section
namespace RankFiveSharpThreeLift
open Polynomial
open RankFiveSharpThreeCore
variable {K:Type*} [Field K]

def shift : Module.End K (Fin 3→K) where
  toFun x:=![0,x 0,x 1]
  map_add' x y:=by funext i; fin_cases i <;> simp
  map_smul' c x:=by funext i; fin_cases i <;> simp

def lower (d:Params K) : Module.End K (Fin 3→K) where
  toFun x:=![d.b1*x 0,d.l*x 0+d.b2*x 1,d.t*x 0+d.m*x 1+d.b3*x 2]
  map_add' x y:=by funext i; fin_cases i <;> simp [mul_add] <;> ring
  map_smul' c x:=by funext i; fin_cases i <;> simp [smul_eq_mul] <;> ring

def native (d:Params K) : RankFiveBlockModel.Data K (Fin 3→K) where
  a:=1
  ε:=d.eps
  d0:=0
  v:=![d.a1,d.a2,d.a3]
  w0:=![1,0,0]
  A:=shift
  B:=lower d

def value (β:K) (v:Vec K) : Fin 3→K := fun i=>(v i).eval β

theorem eval_D (d:Params K) (β:K) (v:Vec K) :
    value β (RankFiveSharpThreeCore.D d v)=
      RankFiveBlockModel.D (native d) β (value β v) := by
  funext i
  fin_cases i <;> simp [value,RankFiveSharpThreeCore.D,RankFiveBlockModel.D,native,
    shift,lower,r,s,LinearMap.add_apply,LinearMap.smul_apply,Pi.add_apply,Pi.smul_apply,
    smul_eq_mul] <;> ring

/-- The polynomial Y is exactly the W-component of (M−ε)d(X)
in the real normalized multiplication table. All three coordinates
are checked by the kernel, not supplied as an unverified premise. -/
theorem eval_Y (d:Params K) (β:K) (w:Fin 3→K) :
    RankFiveBlockModel.stepMinus (native d) β w
      (RankFiveBlockModel.defect (native d) β w)=(0,value β (Y d w)) := by
  apply Prod.ext
  · rfl
  · funext i
    fin_cases i <;> simp [RankFiveBlockModel.stepMinus,RankFiveBlockModel.defect,
      RankFiveBlockModel.defectY,RankFiveBlockModel.baseY,RankFiveBlockModel.col,
      RankFiveBlockModel.alpha,RankFiveBlockModel.D,native,shift,lower,
      value,Y,r,s,RankFiveSharpThreeCore.alpha,c1,c2,c3,LinearMap.add_apply,
      LinearMap.smul_apply,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] <;> ring

theorem native_quadratic (d:Params K) (q2 q1 q0:K)
    (h:RankFiveRelationBridge.CubicRelation (native d) q2 q1 q0) (β:K) (w:Fin 3→K) :
    let T:=RankFiveBlockModel.D (native d) β
    let v:=value β (Y d w)
    T (T v)+(q2+d.eps) • T v+(q1+d.eps*(q2+d.eps)) • v=0 := by
  have hroot:=RankFiveRelationBridge.scalar_root_of_relation (native d) q2 q1 q0
    (by simp [native]) h
  let M:=RankFiveRelationBridge.stepL (native d) β w
  let z0:=RankFiveBlockModel.defect (native d) β w
  have hh:=RankFiveRelationBridge.cubic_split M z0 d.eps q2 q1 q0 hroot (h β w)
  change M (M (M z0-d.eps • z0))+(q2+d.eps) • M (M z0-d.eps • z0)+
     (q1+d.eps*(q2+d.eps)) • (M z0-d.eps • z0)=0 at hh
  have hy:M z0-d.eps • z0=(0,value β (Y d w)) := by
    change RankFiveBlockModel.step (native d) β w z0-(native d).ε • z0=_
    rw [←RankFiveBlockModel.stepMinus_exact]
    exact eval_Y d β w
  rw [hy] at hh
  have hs(u:Fin 3→K):M (0,u)=(0,RankFiveBlockModel.D (native d) β u) := by
    ext <;> simp [M,RankFiveRelationBridge.stepL_apply,RankFiveBlockModel.step]
  rw [hs,hs] at hh
  have hv:=congrArg Prod.snd hh
  simpa using hv

/-- Actual original cubic train-difference relation in the regular
normalized basis is impossible, over an infinite field. The previously
verified arbitrary-base-field theorem permits passage to its AC when
applicable; the present module itself only uses [Infinite K]. -/
theorem no_regular_normalized [Infinite K] (d:Params K) :
    ¬ ∃q2 q1 q0:K,RankFiveRelationBridge.CubicRelation (native d) q2 q1 q0 := by
  rintro ⟨q2,q1,q0,h⟩
  apply quadratic_impossible d (q2+d.eps) (q1+d.eps*(q2+d.eps))
  intro w i
  apply Polynomial.funext
  intro β
  have hv:=congrFun (native_quadratic d q2 q1 q0 h β w) i
  have he1:=congrFun (eval_D d β (Y d w)) i
  have he2:=congrFun (eval_D d β (RankFiveSharpThreeCore.D d (Y d w))) i
  have hve:=eval_D d β (Y d w)
  rw [hve] at he2
  simp only [value,eval_add,eval_mul,eval_C,eval_zero] at he1 he2 ⊢
  rw [he2,he1]
  simpa [Pi.add_apply,Pi.smul_apply,smul_eq_mul,value,mul_comm] using hv

#print axioms eval_Y
#print axioms native_quadratic
#print axioms no_regular_normalized
end RankFiveSharpThreeLift
