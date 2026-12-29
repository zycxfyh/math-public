import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.Prod
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-! Standalone Lean 4.35 candidate, adapted only from the existing uncompiled generic P10 proof. No prior RankFive objects, all dependencies explicit. Independent mathematical layer only; actual original word guards are not proven here. -/

/- Exact source-only projection of the original native word language. -/
namespace RankFiveQ1DoubleWord
variable {R:Type*}[Ring R]
def letter(A B:R)(b:Bool):R:=if b then A else B
def word(A B:R):List Bool→R
  | []=>1
  | b::bs=>letter A B b*word A B bs
theorem word_append(A B:R)(l r:List Bool):word A B (l++r)=word A B l*word A B r:=by
  induction l with
  | nil=>simp [word]
  | cons x xs ih=>simp [word,ih,mul_assoc]
end RankFiveQ1DoubleWord

noncomputable section
namespace RankFiveQ1FeatureLift
open RankFiveQ1DoubleWord
variable {R W:Type*} [CommRing R] [AddCommGroup W] [Module R W]
local notation "E" => Module.End R W

/-- Use the already native word language.  No polynomial evaluation
or finite-field function equality appears in this algebraic core. -/
def Nil (A B:E)(i:ℕ)(x:W):Prop :=
  ∀l:List Bool,i≤l.count true→word A B l x=0

theorem nil_zero(A B:E)(i:ℕ):Nil A B i 0:=by
  intro l hl;exact map_zero _
theorem nil_add(A B:E)(i:ℕ)(x y:W)(hx:Nil A B i x)(hy:Nil A B i y):
    Nil A B i (x+y):=by
  intro l hl;rw [map_add,hx _ hl,hy _ hl,zero_add]
theorem nil_smul(A B:E)(i:ℕ)(c:R)(x:W)(hx:Nil A B i x):
    Nil A B i (c • x):=by
  intro l hl;rw [map_smul,hx _ hl,smul_zero]
theorem nil_mono(A B:E)(i j:ℕ)(h:i≤j)(x:W)(hx:Nil A B i x):Nil A B j x:=by
  intro l hl;exact hx l (h.trans hl)
theorem nil_B(A B:E)(i:ℕ)(x:W)(hx:Nil A B i x):Nil A B i (B x):=by
  intro l hl
  have hh:=hx (l++[false]) (by simpa [List.count_append] using hl)
  rw [word_append] at hh
  simpa [word,letter,Module.End.mul_apply] using hh
theorem nil_A(A B:E)(i:ℕ)(x:W)(hx:Nil A B (i+1) x):Nil A B i (A x):=by
  intro l hl
  have hh:=hx (l++[true]) (by simp [List.count_append];omega)
  rw [word_append] at hh
  simpa [word,letter,Module.End.mul_apply] using hh
theorem nil_A_keep(A B:E)(i:ℕ)(x:W)(hx:Nil A B i x):Nil A B i (A x):=
  nil_A A B i x (nil_mono A B i (i+1) (by omega) x hx)
theorem nil_one_A_zero(A B:E)(x:W)(hx:Nil A B 1 x):A x=0:=by
  simpa [word,letter,Module.End.mul_apply] using hx [true] (by decide)

theorem nil_zero_index(A B:E)(x:W)(h:Nil A B 0 x):x=0:=by
  simpa [word,Module.End.one_apply] using h [] (by simp)

theorem nil_Bshift(A B:E)(β:R)(i:ℕ)(x:W)(h:Nil A B i x):
    Nil A B i ((B+β • A) x):=by
  change Nil A B i (B x+β • A x)
  exact nil_add A B i _ _ (nil_B A B i x h)
    (nil_smul A B i β _ (nil_A_keep A B i x h))

/-- Moving the original generator to a weight-one idempotent replaces
B by B+βA. The exact original count-A guards survive the replacement;
no independent word enumeration or new spectral assertion is needed. -/
theorem nil_word_shift(A B:E)(β:R)(i:ℕ)(x:W)(hx:Nil A B i x)(l:List Bool):
    Nil A B (i-l.count true) (word A (B+β • A) l x):=by
  induction l with
  | nil=>simpa [word] using hx
  | cons b l ih=>
    cases b
    · change Nil A B (i-(false::l).count true) ((B+β • A) (word A (B+β • A) l x))
      have he:(false::l).count true=l.count true:=by simp
      rw [he]
      exact nil_Bshift A B β _ _ ih
    · change Nil A B (i-(true::l).count true) (A (word A (B+β • A) l x))
      have he:(true::l).count true=l.count true+1:=by simp
      rw [he]
      cases hd:i-l.count true with
      | zero=>
        have h0:word A (B+β • A) l x=0:=nil_zero_index A B _ (hd ▸ ih)
        rw [h0,map_zero]
        exact nil_zero A B _
      | succ k=>
        have hK:i-(l.count true+1)=k:=by omega
        rw [hK]
        exact nil_A A B k _ (hd ▸ ih)

theorem nil_shift(A B:E)(β:R)(i:ℕ)(x:W)(hx:Nil A B i x):
    Nil A (B+β • A) i x:=by
  intro l hl
  have h:=nil_word_shift A B β i x hx l
  rw [Nat.sub_eq_zero_of_le hl] at h
  exact nil_zero_index A B _ h

theorem word_guard_shift(A B:E)(β:R)
    (hop:∀l:List Bool,3≤l.count true→word A B l=0):
    ∀l:List Bool,3≤l.count true→word A (B+β • A) l=0:=by
  intro l hl
  apply LinearMap.ext
  intro x
  have hx:Nil A B 3 x:=by intro t ht;rw [hop t ht,LinearMap.zero_apply]
  exact nil_shift A B β 3 x hx l hl

/-- The p-origin action C=2(B+beta A) preserves every original word
annihilator, so recentering does not need a second word-search proof. -/
theorem shifted_C_stable(A B:E)(beta:R):
    ∀i x,Nil A B i x→Nil A B i (((2:R) • (B+beta • A)) x):=by
  intro i x hx
  change Nil A B i ((2:R) • (B x+beta • A x))
  exact nil_smul A B i 2 _ (nil_add A B i _ _
    (nil_B A B i x hx) (nil_smul A B i beta _ (nil_A_keep A B i x hx)))

/-- x, x², x³, y, xy, x²y.  H is a native product module. -/
abbrev H (R W:Type*) := R×R×R×W×W×W
def feature (u:R×W):H R W :=
  (u.1,u.1^2,u.1^3,u.2,u.1 • u.2,u.1^2 • u.2)

def raw (A C:E)(q:R)(v w:W)(z:H R W):H R W :=
  (q*z.1,q^2*z.2.1,q^3*z.2.2.1,
   C z.2.2.2.1+(2:R) • A z.2.2.2.2.1+(2*z.1) • v+z.2.1 • w,
   q • C z.2.2.2.2.1+(2*q) • A z.2.2.2.2.2+(2*q*z.2.1) • v+(q*z.2.2.1) • w,
   q^2 • C z.2.2.2.2.2+(2*q^2*z.2.2.1) • v)

def action(A C:E)(q:R)(v w:W):Module.End R (H R W) where
  toFun:=raw A C q v w
  map_add':=by
    intro x y;ext <;> simp [raw,map_add,map_smul,mul_add,add_smul,smul_add] <;> module
  map_smul':=by
    intro c x;ext <;> simp [raw,map_smul,smul_smul,smul_eq_mul] <;> first | ring | module

def observe : H R W →ₗ[R] R×W where
  toFun z:=(z.1,z.2.2.2.1)
  map_add' _ _:=rfl
  map_smul' _ _:=rfl

def injectLast (y:W):H R W :=(0,0,0,0,0,y)
def step(A C:E)(q:R)(v w:W)(u:R×W):R×W :=
  (q*u.1,C u.2+(2*u.1) • A u.2+(2*u.1) • v+u.1^2 • w)
def residual(A:E)(q:R)(w:W)(u:R×W):W:=
  (2*q^2*u.1^3) • A u.2+(q^2*u.1^4) • w

/-- Exact feature update over every commutative coefficient ring.
Only the last component differs from the finite linear state. -/
theorem feature_step(A C:E)(q:R)(v w:W)(u:R×W):
    feature (step A C q v w u)=
      action A C q v w (feature u)+injectLast (residual A q w u):=by
  ext <;> simp [feature,step,action,raw,injectLast,residual,
    map_smul,smul_add,smul_smul,mul_pow] <;> module

def Good(A B:E)(z:H R W):Prop :=
  z.1=0 ∧ z.2.1=0 ∧ z.2.2.1=0 ∧ z.2.2.2.1=0 ∧
  Nil A B 1 z.2.2.2.2.1 ∧ Nil A B 2 z.2.2.2.2.2

theorem good_last(A B:E)(x:W)(hx:Nil A B 2 x):Good A B (injectLast (R:=R) x):=by
  exact ⟨rfl,rfl,rfl,rfl,nil_zero A B 1,hx⟩

theorem good_action(A B C:E)(q:R)(v w:W)
    (hc:∀i x,Nil A B i x→Nil A B i (C x))(z:H R W)(hz:Good A B z):
    Good A B (action A C q v w z):=by
  rcases z with ⟨x,x2,x3,a,b,c⟩
  change x=0 ∧ x2=0 ∧ x3=0 ∧ a=0 ∧ Nil A B 1 b ∧ Nil A B 2 c at hz
  rcases hz with ⟨rfl,rfl,rfl,rfl,hb,hc'⟩
  have hb0:A b=0:=nil_one_A_zero A B b hb
  have hb':Nil A B 1 (q • C b+(2*q) • A c):=
    nil_add A B 1 _ _ (nil_smul A B 1 q _ (hc 1 b hb))
      (nil_smul A B 1 (2*q) _ (nil_A A B 1 c hc'))
  have hc'':Nil A B 2 (q^2 • C c):=nil_smul A B 2 _ _ (hc 2 c hc')
  change Good A B (raw A C q v w (0,0,0,0,b,c))
  simp [Good,raw,hb0,hb',hc'']

theorem good_pow(A B C:E)(q:R)(v w:W)
    (hc:∀i x,Nil A B i x→Nil A B i (C x))(z:H R W)(hz:Good A B z):
    ∀k,Good A B (((action A C q v w)^k) z):=by
  intro k;induction k with
  | zero=>simpa using hz
  | succ k ih=>rw [pow_succ',Module.End.mul_apply];exact good_action A B C q v w hc _ ih

theorem observe_good(A B:E)(z:H R W)(hz:Good A B z):observe z=0:=by
  change (z.1,z.2.2.2.1)=(0,0)
  rw [hz.1,hz.2.2.2.1]

theorem residual_nil(A B:E)(q:R)(w:W)
    (hop:∀l:List Bool,3≤l.count true→word A B l=0)
    (hw:Nil A B 2 w)(u:R×W):Nil A B 2 (residual A q w u):=by
  have hu:Nil A B 3 u.2:=by intro l hl;rw [hop l hl,LinearMap.zero_apply]
  exact nil_add A B 2 _ _
    (nil_smul A B 2 _ _ (nil_A A B 2 _ hu)) (nil_smul A B 2 _ _ hw)

theorem projected_residual(A B C:E)(q:R)(v w:W)
    (hc:∀i x,Nil A B i x→Nil A B i (C x))
    (hop:∀l:List Bool,3≤l.count true→word A B l=0)
    (hw:Nil A B 2 w)(u:R×W)(k:ℕ):
    observe (((action A C q v w)^k) (injectLast (residual A q w u)))=0:=
  observe_good A B _ (good_pow A B C q v w hc _ (good_last A B _ (residual_nil A B q w hop hw u)) k)

def iter (A C:E)(q:R)(v w:W):ℕ→R×W→R×W
  | 0,u=>u
  | k+1,u=>iter A C q v w k (step A C q v w u)

/-- Exact, including characteristic 5: ordinary repeated recurrence equals
one finite linear model as a polynomial-ring identity, since the residual
dies under every projected power. No division by q and no reconstruction
from point evaluations. -/
theorem projected_iter(A B C:E)(q:R)(v w:W)
    (hc:∀i x,Nil A B i x→Nil A B i (C x))
    (hop:∀l:List Bool,3≤l.count true→word A B l=0)
    (hw:Nil A B 2 w)(k:ℕ)(u:R×W):
    iter A C q v w k u=observe (((action A C q v w)^k) (feature u)):=by
  induction k generalizing u with
  | zero=>simp [iter,observe,feature]
  | succ k ih=>
    rw [iter,ih,feature_step,map_add,map_add,projected_residual A B C q v w hc hop hw,
      add_zero,pow_succ,Module.End.mul_apply]

#print axioms nil_shift
#print axioms word_guard_shift
#print axioms shifted_C_stable
#print axioms feature_step
#print axioms projected_residual
#print axioms projected_iter
end RankFiveQ1FeatureLift
