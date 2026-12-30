/- Candidate direct signed unshuffle, dual to the already accepted signed
shuffle. Terms retain all duplicate ordered pairs; coefficients combine via
evaluation. No general coalgebra or primitive theorem is assumed. -/
import P032SignedShuffle
import Mathlib.Tactic.Ring
namespace P032.Shuffle
variable {α : Type*}

abbrev BiTerm (α : Type*) := ℤ × (List α × List α)

def leftPrepend (a : α) (ts : List (BiTerm α)) : List (BiTerm α) :=
  ts.map (fun t=>(t.1,a::t.2.1,t.2.2))

def rightPrepend (a : α) (ts : List (BiTerm α)) : List (BiTerm α) :=
  ts.map (fun t=>(t.1*oddSign t.2.1.length,t.2.1,a::t.2.2))

/-- The tensor product of odd words uses the crossing sign when a letter
enters the right output and moves past all left letters from the suffix. -/
def unshuffle : List α → List (BiTerm α)
  | [] => [(1,[],[])]
  | a::w => leftPrepend a (unshuffle w) ++ rightPrepend a (unshuffle w)

def biEval (ts : List (BiTerm α)) (f : List α→List α→ℤ) : ℤ :=
  (ts.map fun t=>t.1*f t.2.1 t.2.2).sum

theorem biEval_append (xs ys : List (BiTerm α)) (f : List α→List α→ℤ) :
    biEval (xs++ys) f=biEval xs f+biEval ys f := by
  simp [biEval,List.sum_append]

theorem biEval_left (a : α) (ts : List (BiTerm α)) (f : List α→List α→ℤ) :
    biEval (leftPrepend a ts) f=biEval ts (fun u v=>f (a::u) v) := by
  induction ts with
  | nil=>rfl
  | cons t ts ih=>
    change t.1*f (a::t.2.1) t.2.2+biEval (leftPrepend a ts) f=
      t.1*f (a::t.2.1) t.2.2+biEval ts (fun u v=>f (a::u) v)
    rw [ih]

theorem biEval_right (a : α) (ts : List (BiTerm α)) (f : List α→List α→ℤ) :
    biEval (rightPrepend a ts) f=
      biEval ts (fun u v=>oddSign u.length*f u (a::v)) := by
  induction ts with
  | nil=>rfl
  | cons t ts ih=>
    change (t.1*oddSign t.2.1.length)*f t.2.1 (a::t.2.2)+
      biEval (rightPrepend a ts) f=
      t.1*(oddSign t.2.1.length*f t.2.1 (a::t.2.2))+
      biEval ts (fun u v=>oddSign u.length*f u (a::v))
    rw [ih,mul_assoc]

/-- Exact first-letter expansion, retaining the correct graded sign. -/
theorem unshuffle_eval_cons (a : α) (w : List α) (f : List α→List α→ℤ) :
    biEval (unshuffle (a::w)) f =
      biEval (unshuffle w) (fun u v=>f (a::u) v)+
      biEval (unshuffle w) (fun u v=>oddSign u.length*f u (a::v)) := by
  rw [unshuffle,biEval_append,biEval_left,biEval_right]

theorem unshuffle_support_length (w : List α) :
    ∀ t∈unshuffle w,t.2.1.length+t.2.2.length=w.length := by
  induction w with
  | nil=>simp [unshuffle]
  | cons a w ih=>
    intro t ht
    rw [unshuffle] at ht
    rcases List.mem_append.mp ht with h|h
    · obtain ⟨z,hz,rfl⟩:=List.mem_map.mp h
      have he:=ih z hz
      simp [he] <;> omega
    · obtain ⟨z,hz,rfl⟩:=List.mem_map.mp h
      have he:=ih z hz
      simp [he] <;> omega

/-- A letter is primitive in the actual signed unshuffle test. -/
theorem unshuffle_letter (a : α) (f : List α→List α→ℤ) :
    biEval (unshuffle [a]) f=f [a] []+f [] [a] := by
  simp [unshuffle,leftPrepend,rightPrepend,biEval,oddSign]

/-- Repeated odd letter square is primitive: the ordered mixed pair appears
twice with coefficients +1 and -1, not +1 and +1. -/
theorem unshuffle_odd_square (a : α) (f : List α→List α→ℤ) :
    biEval (unshuffle [a,a]) f=f [a,a] []+f [] [a,a] := by
  simp [unshuffle,leftPrepend,rightPrepend,biEval,oddSign]
  <;> ring

/-- Distinct odd letters have opposite ordered cross terms. -/
theorem unshuffle_two (a b : α) (f : List α→List α→ℤ) :
    biEval (unshuffle [a,b]) f=
      f [a,b] []+f [a] [b]-f [b] [a]+f [] [a,b] := by
  simp [unshuffle,leftPrepend,rightPrepend,biEval,oddSign]
  <;> ring

#print axioms unshuffle_eval_cons
#print axioms unshuffle_support_length
#print axioms unshuffle_letter
#print axioms unshuffle_odd_square
#print axioms unshuffle_two
end P032.Shuffle
