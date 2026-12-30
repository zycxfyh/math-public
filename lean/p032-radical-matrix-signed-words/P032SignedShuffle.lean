/- Candidate signed word algebra interface. Lists retain all signed
interleavings (including repeats); eval sums coefficients, not counts.
Associativity/PBW/Dynkin are not proved in this first local shuffle block. -/
import Mathlib.Data.List.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Lean.Elab.Tactic.Omega
namespace P032.Shuffle
variable {α : Type*}

abbrev Term (α : Type*) := ℤ × List α
def oddSign (n : ℕ) : ℤ := if n%2=0 then 1 else -1

def prepend (a : α) (s : ℤ) (ts : List (Term α)) : List (Term α) :=
  ts.map (fun t=>(s*t.1,a::t.2))

/-- All order-preserving interleavings, with sign for crossings of odd letters. -/
def shuffle : List α → List α → List (Term α)
  | [],v => [(1,v)]
  | a::u,[] => [(1,a::u)]
  | a::u,b::v =>
    prepend a 1 (shuffle u (b::v)) ++
      prepend b (oddSign (u.length+1)) (shuffle (a::u) v)
termination_by u v => u.length+v.length
decreasing_by all_goals (simp_wf <;> omega)

def eval (ts : List (Term α)) (f : List α→ℤ) : ℤ :=
  (ts.map fun t=>t.1*f t.2).sum

theorem eval_append (xs ys : List (Term α)) (f : List α→ℤ) :
    eval (xs++ys) f=eval xs f+eval ys f := by
  simp [eval,List.sum_append]

theorem eval_prepend (a : α) (s : ℤ) (ts : List (Term α)) (f : List α→ℤ) :
    eval (prepend a s ts) f=s*eval ts (fun w=>f (a::w)) := by
  induction ts with
  | nil=>simp [prepend,eval]
  | cons t ts ih=>
    change (s*t.1)*f (a::t.2)+eval (prepend a s ts) f =
      s*(t.1*f (a::t.2)+eval ts (fun w=>f (a::w)))
    rw [ih,Int.mul_add,Int.mul_assoc]

def cutWeight [DecidableEq α] (a : α) (f : List α→ℤ) : List α→ℤ
  | []=>0
  | b::w=>if a=b then f w else 0

theorem eval_zero (ts : List (Term α)) :
    eval ts (fun _=>0)=0 := by simp [eval]

/-- First-letter contraction is a signed derivation at the level of
every coefficient test, for two nonempty words. The two terms are exactly
the two possible colors supplying the first letter. -/
theorem contraction_leibniz [DecidableEq α] (c a b : α) (u v : List α)
    (f : List α→ℤ) :
    eval (shuffle (a::u) (b::v)) (cutWeight c f) =
      (if c=a then eval (shuffle u (b::v)) f else 0)+
      oddSign (u.length+1)*(if c=b then eval (shuffle (a::u) v) f else 0) := by
  rw [shuffle,eval_append,eval_prepend,eval_prepend]
  have he (p : Prop) [Decidable p] (ts : List (Term α)) :
      eval ts (fun w => if p then f w else 0) =
        if p then eval ts f else 0 := by
    by_cases hp : p <;> simp [hp,eval_zero]
  change 1*eval (shuffle u (b::v)) (fun w => if c=a then f w else 0) +
    oddSign (u.length+1)*eval (shuffle (a::u) v) (fun w => if c=b then f w else 0) = _
  rw [Int.one_mul,he (c=a),he (c=b)]

theorem coeff_length (u v : List α) :
    ∀ t ∈ shuffle u v,t.2.length=u.length+v.length := by
  induction u,v using shuffle.induct with
  | case1 v=>simp [shuffle]
  | case2 a u=>simp [shuffle]
  | case3 a u b v ih1 ih2=>
    intro t ht
    rw [shuffle] at ht
    rcases List.mem_append.mp ht with h|h
    · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp h
      have he := ih1 z hz
      simp [he] <;> omega
    · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp h
      have he := ih2 z hz
      simp [he] <;> omega

/-- Empty words are accepted; for a positive word require its last letter
to be in the designated terminal alphabet. -/
def EndGood (P : α→Prop) : List α→Prop
  | []=>True
  | [a]=>P a
  | _::b::w=>EndGood P (b::w)

theorem endGood_tail (P : α→Prop) (a : α) (w : List α) :
    EndGood P (a::w) → EndGood P w := by
  cases w <;> simp [EndGood]

theorem endGood_prepend (P : α→Prop) (a : α) (w : List α)
    (h : w≠[]) (hw : EndGood P w) : EndGood P (a::w) := by
  cases w with
  | nil=>exact (h rfl).elim
  | cons b w=>exact hw

/-- Terminal-letter subspace is closed under the actual signed shuffle
support, not merely under an unsigned count of interleavings. -/
theorem terminal_closed (P : α→Prop) (u v : List α)
    (hu : EndGood P u) (hv : EndGood P v) :
    ∀ t ∈ shuffle u v, EndGood P t.2 := by
  induction u,v using shuffle.induct with
  | case1 v=>simp [shuffle,hv]
  | case2 a u=>simp [shuffle,hu]
  | case3 a u b v ih1 ih2=>
    intro t ht
    rw [shuffle] at ht
    rcases List.mem_append.mp ht with h|h
    · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp h
      have he := coeff_length u (b::v) z hz
      apply endGood_prepend P a z.2 (by intro hz0; simp [hz0] at he <;> omega)
      exact ih1 (endGood_tail P a u hu) hv z hz
    · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp h
      have he := coeff_length (a::u) v z hz
      apply endGood_prepend P b z.2 (by intro hz0; simp [hz0] at he <;> omega)
      exact ih2 hu (endGood_tail P b v hv) z hz

/-- True cancellation for two identical odd letters: unsigned count would
have overlooked the negative crossing coefficient. -/
theorem odd_self_cancel (a : α) (f : List α→ℤ) :
    eval (shuffle [a] [a]) f=0 := by
  simp [shuffle,prepend,eval,oddSign]

#print axioms contraction_leibniz
#print axioms coeff_length
#print axioms terminal_closed
#print axioms odd_self_cancel
end P032.Shuffle
