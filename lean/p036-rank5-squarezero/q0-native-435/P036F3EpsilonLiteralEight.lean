import P036F3EpsilonJointActual
set_option maxRecDepth 4096
/- UNCOMPILED. Convert the small modulation certificates to the literal
   fourth two-step affine difference, via the already verified shift. -/
namespace P036F3Epsilon
open Q0Native P10NativeChart
open P036F3PointwiseCert P036F3PointwiseSound P036F3PointwiseChart
open P036F3EpsilonCert P036F3PointwiseOriginal RankFiveQ1DoubleWord
open scoped BigOperators
variable {W V:Type*}[AddCommGroup W][Module F W][AddCommGroup V][Module F V]
local notation "Ew"=>Module.End F W

def C4Shape (p:OpPoly):Bool:=
  p.all (fun z=>decide (5≤z.1.length∨z.1=[false,false,false,false]))

theorem C4_shape (u:F):C4Shape (opPow (Cpoly u) 4)=true:=by
  rcases field_cases u with hz|ho|hn <;> subst u <;> decide

theorem evalOp_long_zero (A J:Ew) (x:W) (p:OpPoly) (hs:C4Shape p=true)
    (h5:∀l:List Bool,5≤l.length→word A J l=0) (hJ3:J^3=0):
    evalOp A J x p=0:=by
  induction p with
  | nil=>rfl
  | cons z p ih=>
    rcases z with ⟨l,c⟩
    have h:(5≤l.length∨l=[false,false,false,false]) ∧ C4Shape p=true:=by
      simpa [C4Shape,List.all_cons,Bool.and_eq_true] using hs
    have hz:word A J l x=0:=by
      rcases h.1 with hl|hl
      · rw [h5 l hl,LinearMap.zero_apply]
      · have hJ4:J^4=0:=by rw [pow_succ,hJ3,zero_mul]
        rw [hl]
        simpa [word,letter,pow_succ',Module.End.mul_apply,Module.End.one_apply] using
          LinearMap.congr_fun hJ4 x
    rw [evalOp,hz,smul_zero,zero_add,ih h.2]

theorem C4_zero (A J:Ew) (u:F) (h5:∀l:List Bool,5≤l.length→word A J l=0)
    (hJ3:J^3=0):(Cop J A u)^4=0:=by
  apply LinearMap.ext
  intro x
  rw [←eval_Cpow]
  exact evalOp_long_zero A J x _ (C4_shape u) h5 hJ3

theorem C3d_zero {A J:Ew}{v w:W}(h:WordRel J A v w)
    (h5:∀l:List Bool,5≤l.length→word A J l=0) (u:F):
    ((Cop J A u)^3) (eval A J v w (dpoly u))=0:=by
  have hv (l:List Bool) (hl:6≤l.length):word A J l v=0:=by rw [h5 l (by omega),LinearMap.zero_apply]
  have hw (l:List Bool) (hl:6≤l.length):word A J l w=0:=by rw [h5 l (by omega),LinearMap.zero_apply]
  rcases field_cases u with h0|h1|hn
  · rw [h0]; simp [dpoly,eval]
  · rw [h1]; exact finish68 h hv hw
  · rw [hn]
    have he:(-1:F)=2:=by decide
    rw [he]; exact finish71 h hv hw

theorem ev_cube_shift {R:Type*}[Ring R][Algebra F R](X:R):
    ev X [2,0,0,1]=(X-1)^3:=by
  have h2:(2:F)=-1:=by decide
  calc ev X [2,0,0,1]=X^3-1:=by simp [ev,h2,pow_succ',pow_succ,mul_assoc,sub_eq_add_neg] <;> abel
       _=X^3-(3:R)*X^2+(3:R)*X-1:=by simp [char_three R]
       _=(X-1)^3:=by noncomm_ring

-- Exact same native sequence calculus as verified upper20; only initial
-- difference is required to be killed, not the entire endomorphism.
theorem actual_sequence_initial (l:P) (B:Module.End F W) (s:Nat→V)
    (g:Nat→W) (J:W→ₗ[F]V)
    (hstep:∀n,g (n+1)=B (g n))
    (hdiff:∀n,s (2*n+2)-s (2*n)=J (g n))
    (hkill:ev B l (g 0)=0):
    ∑i∈Finset.range (recurrenceCoeffs l).length,
      ((recurrenceCoeffs l).getD i 0) • s i=0:=by
  have he:ev (shift V) (recurrenceCoeffs l)=ev ((shift V)*(shift V)) l*((shift V)*(shift V)-1):=by
    rw [recurrenceCoeffs,ev_normalize,ev_mul,ev_even,evalAP]
  have hz:ev (shift V) (recurrenceCoeffs l) s 0=0:=by
    rw [he,Module.End.mul_apply]
    let f:=((shift V)*(shift V)-1) s
    have hfn:(fun i=>f (2*i))=(fun i=>J (g i)):=by
      funext i
      change s (2*i+1+1)-s (2*i)=J (g i)
      rw [show 2*i+1+1=2*i+2 by omega,hdiff]
    change ev ((shift V)*(shift V)) l f (2*0)=0
    rw [shift2_projection,hfn,shift_eval_map,shift_eval_orbit B g hstep,hkill,map_zero]
  simpa [shift_eval_sum] using hz

variable {m:Q0Native.Mul F V}{N p:V}{S:Submodule F V}

theorem chart_literal_eight (c:Chart m N p S) (he:c.ε=1)
    (hpp:m p p=p) (hcomm:∀x y,m x y=m y x)
    (hWW:∀x∈S,∀y∈S,m x y=0)
    (hC4:∀u,(Cop (c.T-1) c.A u)^4=0)
    (hCd:∀u,((Cop (c.T-1) c.A u)^3)
      (eval c.A (c.T-1) c.v c.w (dpoly u))=0)
    (u:F) (y:S):
    let l:=recurrenceCoeffs [2,0,0,1]
    ∑i∈Finset.range l.length,(l.getD i 0) • plenary m (point p N S u y) i=0:=by
  let C:=Cop (c.T-1) c.A u
  let d:=eval c.A (c.T-1) c.v c.w (dpoly u)
  let g (i:Nat):S:=ys c u y (i+1)-ys c u y i
  have hBC:B c u-1=C:=by
    dsimp [B,D,C,Cop]
    have ht:1+(c.T-1)=c.T:=by abel
    rw [ht]
    have hn:(-u) • c.A= -(u • c.A):=by
      ext x
      simp [LinearMap.smul_apply,neg_smul]
    rw [hn]
    simp only [sub_eq_add_neg]
  have hd:G c u 0=d:=by
    have h2:(2:F)=-1:=by decide
    have forceF (x z:S):((1:F) • x=z)→x=z:=by simpa
    rcases field_cases u with h0|h1|hn <;> subst u <;>
      simp [G,chartStep,he,d,dpoly,eval,val,word,letter,h2,
      Module.End.mul_apply,Module.End.one_apply,LinearMap.sub_apply,
      map_add,map_sub,map_smul,smul_add,smul_smul]
    all_goals
      apply forceF
      match_scalars <;> decide
  have hg:g 0=C y+d:=by
    change G c u y-y=C y+d
    have hh:=two_step_diff c he u y 0
    rw [sub_zero,hd] at hh
    have hh':G c u y=B c u y+d:=eq_add_of_sub_eq hh
    rw [hh',←hBC,LinearMap.sub_apply,Module.End.one_apply]
    abel
  have hkill:ev (B c u) [2,0,0,1] (g 0)=0:=by
    rw [ev_cube_shift,hBC,hg,map_add]
    rw [←Module.End.mul_apply,←pow_succ,hC4 u,LinearMap.zero_apply,zero_add]
    exact hCd u
  exact actual_sequence_initial [2,0,0,1] (B c u)
    (fun i=>plenary m (point p N S u y) i) g S.subtype
    (fun i=>delta_step c he u y i) (fun i=>ambient_diff c he hpp hcomm hWW u y i) hkill

end P036F3Epsilon
