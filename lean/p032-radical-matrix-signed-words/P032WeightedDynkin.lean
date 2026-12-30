/- Candidate weighted right nested Dynkin bracket on signed word polynomials.
No assumption that ungraded Lie brackets are the graded ones. No PBW
or convolution identity in this block; it verifies the prefix recursion
and coefficient-kernel persistence needed by the later projection. -/
import P032SignedShuffle
import Mathlib.Tactic.Ring
namespace P032.Shuffle
variable {α : Type*}

def appendLetter (a : α) (s : ℤ) (ts : List (Term α)) : List (Term α) :=
  ts.map (fun t=>(s*t.1,t.2++[a]))

theorem eval_appendLetter (a : α) (s : ℤ) (ts : List (Term α)) (f : List α→ℤ) :
    eval (appendLetter a s ts) f=s*eval ts (fun w=>f (w++[a])) := by
  induction ts with
  | nil=>simp [appendLetter,eval]
  | cons t ts ih=>
    change (s*t.1)*f (t.2++[a])+eval (appendLetter a s ts) f =
      s*(t.1*f (t.2++[a])+eval ts (fun w=>f (w++[a])))
    rw [ih,mul_add,mul_assoc]

/-- For an odd letter and a homogeneous operand of degree d, [a,z]
equals az−(-1)^d za. The sign is kept in the coefficient list. -/
def bracketPrefix (a : α) (d : ℕ) (ts : List (Term α)) : List (Term α) :=
  prepend a 1 ts ++ appendLetter a (-oddSign d) ts

theorem eval_bracketPrefix (a : α) (d : ℕ) (ts : List (Term α))
    (f : List α→ℤ) :
    eval (bracketPrefix a d ts) f =
      eval ts (fun w=>f (a::w))-oddSign d*eval ts (fun w=>f (w++[a])) := by
  rw [bracketPrefix,eval_append,eval_prepend,eval_appendLetter,one_mul,neg_mul,sub_eq_add_neg]

/-- Last letter has Euler weight 1 if from L, 0 if from B. All subsequent
brackets are right nested with the actual super sign. -/
def dynkin (L : α→Bool) : List α→List (Term α)
  | []=>[]
  | [a]=>if L a then [(1,[a])] else []
  | a::b::w=>bracketPrefix a (w.length+1) (dynkin L (b::w))

theorem dynkin_prefix (L : α→Bool) (a : α) (w : List α) (h : w≠[]) :
    dynkin L (a::w)=bracketPrefix a w.length (dynkin L w) := by
  cases w with
  | nil=>exact (h rfl).elim
  | cons b w=>rfl

/-- Every word ending in the discarded complement B has zero Dynkin image,
including repeated odd letters. -/
theorem dynkin_last_zero (L : α→Bool) (a : α) (h : L a=false) (w : List α) :
    dynkin L (w++[a])=[] := by
  induction w with
  | nil=>simp [dynkin,h]
  | cons b w ih=>
    rw [List.cons_append,dynkin_prefix L b (w++[a]) (by simp),ih]
    simp [bracketPrefix,prepend,appendLetter]

/-- The coefficient-kernel on nonempty homogeneous words is closed under
prefix insertion, provided all linear tests vanish. This local lemma is
not a theorem about arbitrary linear combinations across degrees; the
finite-degree linear extension is a later obligation. -/
theorem dynkin_prefix_kernel (L : α→Bool) (a : α) (w : List α)
    (hw : w≠[]) (hz : ∀ f : List α→ℤ,eval (dynkin L w) f=0) :
    ∀ f : List α→ℤ,eval (dynkin L (a::w)) f=0 := by
  intro f
  rw [dynkin_prefix L a w hw,eval_bracketPrefix,hz,hz,mul_zero,sub_zero]

/-- Odd repeated letter gives the super bracket [a,a]=2aa, rather than
the identically zero ordinary Lie bracket. -/
theorem dynkin_odd_square (L : α→Bool) (a : α) (ha : L a=true)
    (f : List α→ℤ) :
    eval (dynkin L [a,a]) f=2*f [a,a] := by
  rw [dynkin_prefix L a [a] (by simp),eval_bracketPrefix]
  simp [dynkin,ha,eval,oddSign,two_mul,sub_neg_eq_add]

/-- Linear extension of the weighted Dynkin word map on finite signed
polynomials; repeated terms are deliberately summed by eval. -/
def scaleTerms (s : ℤ) (ts : List (Term α)) : List (Term α) :=
  ts.map (fun t=>(s*t.1,t.2))

theorem eval_scaleTerms (s : ℤ) (ts : List (Term α)) (f : List α→ℤ) :
    eval (scaleTerms s ts) f=s*eval ts f := by
  induction ts with
  | nil=>simp [eval,scaleTerms]
  | cons t ts ih=>
    change (s*t.1)*f t.2+eval (scaleTerms s ts) f=
      s*(t.1*f t.2+eval ts f)
    rw [ih,mul_add,mul_assoc]

def dynkinPoly (L : α→Bool) : List (Term α)→List (Term α)
  | []=>[]
  | t::ts=>scaleTerms t.1 (dynkin L t.2)++dynkinPoly L ts

theorem poly_eval_cons (L : α→Bool) (t : Term α) (ts : List (Term α))
    (f : List α→ℤ) :
    eval (dynkinPoly L (t::ts)) f=
      t.1*eval (dynkin L t.2) f+eval (dynkinPoly L ts) f := by
  rw [dynkinPoly,eval_append,eval_scaleTerms]

/-- Polynomial-level prefix recursion, crucially using a common positive
length. It is an exact identity of every coefficient test (over ℤ). -/
theorem poly_prefix_identity (L : α→Bool) (a : α) (n : ℕ) (hn : 0<n)
    (ts : List (Term α)) (hh : ∀ t ∈ ts,t.2.length=n) (f : List α→ℤ) :
    eval (dynkinPoly L (prepend a 1 ts)) f =
      eval (dynkinPoly L ts) (fun w=>f (a::w))-
      oddSign n*eval (dynkinPoly L ts) (fun w=>f (w++[a])) := by
  induction ts with
  | nil=>simp [prepend,dynkinPoly,eval]
  | cons t ts ih=>
    have ht := hh t (by simp)
    have hrest : ∀ z ∈ ts,z.2.length=n := fun z hz=>hh z (by simp [hz])
    have hne : t.2≠[] := by intro he; simp [he] at ht; omega
    change eval (dynkinPoly L ((1*t.1,a::t.2)::prepend a 1 ts)) f=_
    simp only [poly_eval_cons]
    rw [dynkin_prefix L a t.2 hne,eval_bracketPrefix,ht,ih hrest]
    ring

theorem poly_prefix_kernel (L : α→Bool) (a : α) (n : ℕ) (hn : 0<n)
    (ts : List (Term α)) (hh : ∀ t ∈ ts,t.2.length=n)
    (hz : ∀ f : List α→ℤ,eval (dynkinPoly L ts) f=0) :
    ∀ f : List α→ℤ,eval (dynkinPoly L (prepend a 1 ts)) f=0 := by
  intro f
  rw [poly_prefix_identity L a n hn ts hh,hz,hz,mul_zero,sub_zero]

/-- Positive-degree condition cannot be dropped. The empty word has
zero Dynkin image, but an L-letter has image itself. -/
theorem empty_prefix_negative (L : α→Bool) (a : α) (ha : L a=true) :
    (∀ f : List α→ℤ,eval (dynkin L []) f=0) ∧
    eval (dynkin L [a]) (fun _=>1)=1 := by
  simp [dynkin,ha,eval]

#print axioms empty_prefix_negative
#print axioms poly_prefix_identity
#print axioms poly_prefix_kernel
#print axioms eval_bracketPrefix
#print axioms dynkin_last_zero
#print axioms dynkin_prefix_kernel
#print axioms dynkin_odd_square
end P032.Shuffle
