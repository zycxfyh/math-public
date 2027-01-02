import Q810FullCounterexampleStatement
import Q810ModularOriginal

/-! Exact original-scope consumer of the already-verified SourceNearest API. -/

namespace Q810.Counterexample

def RefutedSourceGoal : Prop :=
  ∃ n : ℕ, 2≤n ∧ ∃ G : SimpleGraph (Fin n),
    ¬ Q810.ModularChallenge.SourceNearest G

end Q810.Counterexample
