import Mathlib.Tactic.NoncommRing
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module

noncomputable section
namespace RankFiveQ1DoubleWord
variable {R:Type*} [Ring R]

-- Prefer an exact hypothesis interface for the fully reduced operator
-- products, proven from the raw identities in the companion module.
structure FiveWords (A N:R) : Prop where
  NN:N*N=0
  AAAA:A*A*A*A=0
  ANAAA:A*N*A*A*A=0
  AANAA:A*A*N*A*A=0
  NANAA:N*A*N*A*A=0
  AAANA:A*A*A*N*A=0
  NAANA:N*A*A*N*A=0
  ANANA:A*N*A*N*A=0
  NAAAN:N*A*A*A*N=0
  ANAAN:A*N*A*A*N=0
  AANAN:A*A*N*A*N=0
  NANAN:N*A*N*A*N=0

def letter (A N:R) (b:Bool):R:=if b then A else N
def word (A N:R) : List Bool→R
  | []=>1
  | b::bs=>letter A N b*word A N bs
theorem word_append (A N:R) (l r:List Bool) :
    word A N (l++r)=word A N l*word A N r := by
  induction l with
  | nil => simp [word]
  | cons x xs ih => simp [word,ih,mul_assoc]
theorem five_zero (A N:R) (h:FiveWords A N)
    (l:List Bool) (hl:l.length=5) : word A N l=0 := by
  rcases l with _|⟨a,l⟩
  · simp at hl
  rcases l with _|⟨b,l⟩
  · simp at hl
  rcases l with _|⟨c,l⟩
  · simp at hl
  rcases l with _|⟨d,l⟩
  · simp at hl
  rcases l with _|⟨e,l⟩
  · simp at hl
  rcases l with _|⟨f,l⟩
  · cases a <;> cases b <;> cases c <;> cases d <;> cases e <;>
      simp [word,letter,←mul_assoc,h.NN,h.AAAA,h.ANAAA,h.AANAA,h.NANAA,
        h.AAANA,h.NAANA,h.ANANA,h.NAAAN,h.ANAAN,h.AANAN,h.NANAN] <;>
      try rw [mul_assoc]
  · simp at hl

theorem long_zero (A N:R) (h:FiveWords A N)
    (l:List Bool) (hl:5≤l.length) : word A N l=0 := by
  rw [←List.take_append_drop 5 l,word_append,five_zero A N h (l.take 5) (by simp [Nat.min_eq_left hl]),zero_mul]

/-- Four occurrences of A kill regardless of intervening N. For a
length-four word they force all letters A; longer words are already zero. -/
theorem four_A_zero (A N:R) (h:FiveWords A N)
    (l:List Bool) (hl:4≤l.count true) : word A N l=0 := by
  by_cases hf:5≤l.length
  · exact long_zero A N h l hf
  · rcases l with _|⟨a,l⟩
    · simp at hl
    rcases l with _|⟨b,l⟩
    · cases a <;> simp at hl
    rcases l with _|⟨c,l⟩
    · cases a <;> cases b <;> simp at hl
    rcases l with _|⟨d,l⟩
    · cases a <;> cases b <;> cases c <;> simp at hl
    rcases l with _|⟨e,l⟩
    · cases a <;> cases b <;> cases c <;> cases d <;> simp at hl
      simpa [word,letter,←mul_assoc] using h.AAAA
    · simp at hf

#print axioms five_zero
#print axioms four_A_zero
end RankFiveQ1DoubleWord
