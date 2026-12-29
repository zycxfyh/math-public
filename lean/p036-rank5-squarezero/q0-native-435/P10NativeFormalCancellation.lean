import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.Prod
import Mathlib.Tactic.NoncommRing
import P10NativeFeature

/-! UNCOMPILED. Genuine formal-polynomial coefficient cancellation over a
noncommutative endomorphism ring. This is the only new monogenic-to-P²
mechanism, no algebraic closure, determinant or old 4.38 objects. -/
noncomputable section
namespace P10NativeFormalCancellation
open Polynomial
open scoped Polynomial
variable {R:Type*}[Ring R]

/-- Central translation, using the pinned native eval₂RingHom' API,
which does not require commutative coefficients. -/
def up:R[X]→+*R[X]:=Polynomial.eval₂RingHom' Polynomial.C (X+1) (by
  intro a
  change C a*(X+1)=(X+1)*C a
  rw [mul_add,add_mul,Polynomial.X_mul,mul_one,one_mul])

def down:R[X]→+*R[X]:=Polynomial.eval₂RingHom' Polynomial.C (X-1) (by
  intro a
  change C a*(X-1)=(X-1)*C a
  rw [mul_sub,sub_mul,Polynomial.X_mul,mul_one,one_mul])

@[simp] theorem up_C(a:R):up (C a)=C a:=by
  change Polynomial.eval₂ C (X+1) (C a)=C a
  rw [Polynomial.eval₂_C]
@[simp] theorem down_C(a:R):down (C a)=C a:=by
  change Polynomial.eval₂ C (X-1) (C a)=C a
  rw [Polynomial.eval₂_C]
@[simp] theorem up_X:up (X:R[X])=X+1:=by
  change Polynomial.eval₂ C (X+1) X=X+1
  rw [Polynomial.eval₂_X]
@[simp] theorem down_X:down (X:R[X])=X-1:=by
  change Polynomial.eval₂ C (X-1) X=X-1
  rw [Polynomial.eval₂_X]

theorem down_up(p:R[X]):down (up p)=p:=by
  induction p using Polynomial.induction_on' with
  | add p q hp hq=>simp [hp,hq,map_add]
  | monomial n a=>
    rw [←Polynomial.C_mul_X_pow_eq_monomial]
    simp [map_mul,map_pow,map_add,sub_add_cancel]

/-- Low-order coefficient cancellation: the first surviving coefficient
of a product has only one potentially nonzero summand. Formulated
inductively to avoid a minimum/support-choice lemma. -/
theorem coeff_cancel(F Z:R[X])(n:Nat)
    (h: F*Z=0)(hLow:∀i<n,F.coeff i=0):
    F.coeff n*Z.coeff 0=0:=by
  have he:=congrArg (fun p:R[X]=>p.coeff n) h
  rw [Polynomial.coeff_mul,Polynomial.coeff_zero] at he
  rw [Finset.sum_eq_single (n,0)] at he
  · exact he
  · intro x hx hne
    have hx':x.1+x.2=n:=Finset.mem_antidiagonal.mp hx
    have hi:x.1<n:=by
      by_contra! hbad
      have h1:x.1=n:=by omega
      have h2:x.2=0:=by omega
      exact hne (Prod.ext h1 h2)
    rw [hLow _ hi,zero_mul]
  · intro hn
    exact (hn (Finset.mem_antidiagonal.mpr (by simp))).elim

theorem formal_zero_of_generation(F:R[X])(Z:Set R[X])
    (hKill:∀z∈Z,F*z=0)
    (hCoeff:∀n,(∀z∈Z,F.coeff n*z.coeff 0=0)→F.coeff n=0):
    F=0:=by
  ext n
  have h:∀k:Nat,F.coeff k=0:=by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih=>
      apply hCoeff
      intro z hz
      exact coeff_cancel F z k (hKill z hz) (fun i hi=>ih i hi)
  simpa using h n

/-- Cancellation of the variable X does not use absence of zero divisors
in R. The coefficients of X are central and shift exactly. -/
theorem cancel_X(F:R[X])(h:F*X=0):F=0:=by
  apply Polynomial.mul_X_pow_eq_zero (n:=1)
  simpa using h

/-- A formal vector killed by F remains killed after A if F A X=G F.
This version is used with the nonzero scalar d already divided out. -/
theorem stable_formal(F A G Z:R[X])
    (h: F*A*X=G*F)(hz:F*Z=0):
    F*(A*Z)=0:=by
  apply cancel_X
  calc
    F*(A*Z)*X=F*A*X*Z:=by
      have he:Z*X=X*Z:=Polynomial.X_mul.symm
      rw [←mul_assoc,mul_assoc (F*A),he,←mul_assoc]
    _=0:=by rw [h,mul_assoc,hz,mul_zero]

section NativeModule
open RankFiveQ1DoubleWord
variable {K W:Type*}[Field K][AddCommGroup W][Module K W]
local notation "E" => Module.End K W
local notation "B" => Module.End K (K×W)

/-- The literal two-seed generation obligation, extracted from actual
E and g=E²−E. It is strictly stronger than generation by v,w. -/
def Generated(A T:E)(v w:W):Prop:=
  ∀S:Submodule K W,v∈S→w∈S→
    (∀x∈S,A x∈S)→(∀x∈S,T x∈S)→S=⊤

def diagonal(A:E):B where
  toFun x:=(0,A x.2)
  map_add' x y:=by simp
  map_smul' c x:=by simp

def column(v:W):B where
  toFun x:=(0,x.1 • v)
  map_add' x y:=by simp [add_smul]
  map_smul' c x:=by simp [smul_smul,smul_eq_mul]

theorem diagonal_column(A:E)(v:W):
    diagonal A*column v=column (A v):=by
  ext x <;> simp [diagonal,column,Module.End.mul_apply,map_smul]

theorem column_apply(A:E)(v:W):
    column v ((1:K),(0:W))=(0,v):=by simp [column]

/-- If an endomorphism vanishes on all word images of the two generator
seeds, it vanishes on the W corner. This is a native Submodule proof,
not an assumed basis/span certificate. -/
theorem generated_kills_corner(A T:E)(v w:W)(h:Generated A T v w)
    (F:B)(hv:∀l:List Bool,F (0,word A T l v)=0)
    (hw:∀l:List Bool,F (0,word A T l w)=0):
    ∀x:W,F (0,x)=0:=by
  let S:Submodule K W:=
    {carrier:={x|∀l:List Bool,F (0,word A T l x)=0}
     zero_mem':=by
       intro l
       change F ((0:K),word A T l (0:W))=0
       rw [map_zero]
       exact map_zero F
     add_mem':=by
       intro x y hx hy l
       have he:((0:K),word A T l (x+y))=((0:K),word A T l x)+((0:K),word A T l y):=by simp
       rw [he,map_add,hx l,hy l,add_zero]
     smul_mem':=by
       intro c x hx l
       have he:((0:K),word A T l (c • x))=c • ((0:K),word A T l x):=by simp
       rw [he,map_smul,hx l,smul_zero]}
  have hA:∀x∈S,A x∈S:=by
    intro x hx l
    have hh:=hx (l++[true])
    rw [word_append] at hh
    simpa [word,letter,Module.End.mul_apply] using hh
  have hT:∀x∈S,T x∈S:=by
    intro x hx l
    have hh:=hx (l++[false])
    rw [word_append] at hh
    simpa [word,letter,Module.End.mul_apply] using hh
  have hs:=h S hv hw hA hT
  intro x
  have hx:x∈S:=by rw [hs];exact Submodule.mem_top
  simpa [word,Module.End.one_apply] using hx []

/-- Core formal monogenic cancellation with native columns and a W
right-corner restriction. In applications F is the shifted P(D)^2
restriction, and seeds are shifted v_t,w_t; no finite-field pointwise
function equality stands in for a formal-polynomial product. -/
theorem formal_corner_zero(A T:E)(v w:W)(h:Generated A T v w)
    (F:B[X])(ZV ZW:List Bool→B[X])
    (hV:∀l,F*ZV l=0)(hW:∀l,F*ZW l=0)
    (hVe:∀l,(ZV l).coeff 0=column (word A T l v))
    (hWe:∀l,(ZW l).coeff 0=column (word A T l w))
    (hCorner:F=F*C (diagonal (1:E))):F=0:=by
  let Z:Set B[X]:=Set.range ZV∪Set.range ZW
  apply formal_zero_of_generation F Z
  · intro z hz
    rcases hz with hv|hw
    · obtain ⟨l,rfl⟩:=hv;exact hV l
    · obtain ⟨l,rfl⟩:=hw;exact hW l
  · intro n hn
    have hv:∀l:List Bool,F.coeff n (0,word A T l v)=0:=by
      intro l
      have he:=hn (ZV l) (Or.inl ⟨l,rfl⟩)
      rw [hVe] at he
      have hh:=congrArg (fun f:B=>f ((1:K),(0:W))) he
      simpa [column,Module.End.mul_apply] using hh
    have hw:∀l:List Bool,F.coeff n (0,word A T l w)=0:=by
      intro l
      have he:=hn (ZW l) (Or.inr ⟨l,rfl⟩)
      rw [hWe] at he
      have hh:=congrArg (fun f:B=>f ((1:K),(0:W))) he
      simpa [column,Module.End.mul_apply] using hh
    have ha:=generated_kills_corner A T v w h (F.coeff n) hv hw
    have hc:=congrArg (fun p:B[X]=>p.coeff n) hCorner
    rw [Polynomial.coeff_mul_C] at hc
    apply LinearMap.ext
    intro x
    rw [hc,Module.End.mul_apply]
    change F.coeff n ((0:K),x.2)=(0:B) x
    rw [ha,LinearMap.zero_apply]
end NativeModule
#print axioms down_up
#print axioms formal_zero_of_generation
#print axioms stable_formal
#print axioms generated_kills_corner
#print axioms formal_corner_zero
end P10NativeFormalCancellation
