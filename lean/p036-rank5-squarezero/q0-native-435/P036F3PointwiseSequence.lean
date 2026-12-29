import P036F3PointwiseRestrict
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Lean.Elab.Tactic.Omega

/- UNCOMPILED. Native list Horner applied to a linear shift of sequences.
   Exact monic recurrence coefficients from the already checked row L. -/
namespace P036F3PointwiseSound
open P036F3PointwiseCert
open scoped BigOperators

variable {W V : Type*} [AddCommGroup W] [Module F W]
  [AddCommGroup V] [Module F V]

def shift (W : Type*) [AddCommGroup W] [Module F W] :
    Module.End F (Nat→W) where
  toFun s n := s (n+1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem shift_apply (s:Nat→W) (n:Nat) : shift W s n=s (n+1) := rfl

@[simp] theorem sc_end_apply (a:F) (x:W) : (sc a : Module.End F W) x=a • x := by
  simp [sc,Algebra.algebraMap_eq_smul_one]

theorem shift_eval_map (J:W→ₗ[F]V) (l:P) (g:Nat→W) (n:Nat) :
    ev (shift V) l (fun i=>J (g i)) n=J (ev (shift W) l g n) := by
  induction l generalizing n with
  | nil => simp [ev]
  | cons a as ih =>
    simp only [ev,LinearMap.add_apply,sc_end_apply,Pi.add_apply,Pi.smul_apply,
      Module.End.mul_apply,shift_apply,ih,map_add,map_smul]

theorem shift_eval_orbit (B:Module.End F W) (g:Nat→W)
    (h:∀n,g (n+1)=B (g n)) (l:P) (n:Nat) :
    ev (shift W) l g n=ev B l (g n) := by
  induction l generalizing n with
  | nil => simp [ev]
  | cons a as ih =>
    simp only [ev,LinearMap.add_apply,sc_end_apply,Pi.add_apply,Pi.smul_apply,
      Module.End.mul_apply,shift_apply,ih,h]
    -- Horner order is harmless because ev B as commutes with B.
    have hc:=LinearMap.congr_fun (ev_self_comm B as) (g n)
    simpa only [Module.End.mul_apply] using congrArg (fun z=>a • g n+z) hc.symm

theorem shift2_projection (l:P) (s:Nat→V) (n:Nat) :
    ev ((shift V)*(shift V)) l s (2*n) =
      ev (shift V) l (fun i=>s (2*i)) n := by
  induction l generalizing n with
  | nil => simp [ev]
  | cons a as ih =>
    simp only [ev,LinearMap.add_apply,sc_end_apply,Pi.add_apply,Pi.smul_apply,
      Module.End.mul_apply,shift_apply]
    rw [show 2*n+1+1=2*(n+1) by omega,ih]

-- A trailing zero is intentional. norm removes it after multiplication
-- by X²−1; no polynomial degree library or new table is needed.
def evenCoeffs : P→P
  | []=>[]
  | a::as=>a::0::evenCoeffs as

theorem ev_even {R:Type*}[Ring R][Algebra F R] (X:R) (l:P) :
    ev X (evenCoeffs l)=ev (X*X) l := by
  induction l with
  | nil=>rfl
  | cons a as ih=>simp [evenCoeffs,ev,ih,mul_assoc]

def recurrenceCoeffs (l:P):P:=norm (mul (evenCoeffs l) aPoly)

theorem row_recurrence_shape (p0 p1:F) :
    let l:=recurrenceCoeffs (rowFor p0 p1).L
    0<l.length ∧ l.length≤21 ∧ l.getD (l.length-1) 0=1 := by
  fin_cases p0 <;> fin_cases p1 <;> decide

-- Literal coefficient identity at n, i.e. a0*s(n)+...+ak*s(n+k).
theorem shift_eval_sum (l:P) (s:Nat→V) (n:Nat) :
    ev (shift V) l s n=∑ i∈Finset.range l.length,(l.getD i 0) • s (n+i) := by
  induction l generalizing n with
  | nil=>simp [ev]
  | cons a as ih=>
    simp only [ev,LinearMap.add_apply,sc_end_apply,Pi.add_apply,Pi.smul_apply,
      Module.End.mul_apply,shift_apply,ih,List.length_cons]
    rw [Finset.sum_range_succ']
    simp [List.getD, Nat.add_assoc,Nat.add_comm,Nat.add_left_comm,add_comm]

theorem actual_sequence_relation (l:P) (B:Module.End F W) (s:Nat→V)
    (g:Nat→W) (J:W→ₗ[F]V)
    (hstep:∀n,g (n+1)=B (g n))
    (hdiff:∀n,s (2*n+2)-s (2*n)=J (g n))
    (hkill:ev B l=0) :
    ∑ i∈Finset.range (recurrenceCoeffs l).length,
        ((recurrenceCoeffs l).getD i 0) • s i=0 := by
  have he:ev (shift V) (recurrenceCoeffs l)=
      ev ((shift V)*(shift V)) l*((shift V)*(shift V)-1) := by
    rw [recurrenceCoeffs,ev_normalize,ev_mul,ev_even,evalAP]
  have hz:ev (shift V) (recurrenceCoeffs l) s 0=0 := by
    rw [he,Module.End.mul_apply]
    let f:=((shift V)*(shift V)-1) s
    have hfn:(fun i=>f (2*i))=(fun i=>J (g i)):=by
      funext i
      change s (2*i+1+1)-s (2*i)=J (g i)
      rw [show 2*i+1+1=2*i+2 by omega,hdiff]
    change ev ((shift V)*(shift V)) l f (2*0)=0
    rw [shift2_projection, hfn, shift_eval_map, shift_eval_orbit B g hstep,
      hkill,LinearMap.zero_apply,map_zero]
  simpa [shift_eval_sum] using hz

end P036F3PointwiseSound
