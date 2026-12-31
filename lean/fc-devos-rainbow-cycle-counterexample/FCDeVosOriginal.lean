import FCDeVosReach
import FCDeVosCycles

namespace FCDeVos

-- This is a genuinely nonempty four-colour witness, not an empty palette loophole.
theorem counterexample :
    ∃ (T : Digraph (Fin 6)) (c : Fin 6 → Fin 6 → Fin 4),
      IsTournament T ∧ ¬ HasRainbowCycle T c ∧
        (∀ i, ∃ a b, T.Adj a b ∧ c a b = i) ∧
        ¬ (∃ v, ∀ w, MonoReachable T c v w) :=
  ⟨G,col,tournament,no_rainbow_cycle,uses_every_colour,no_monosource⟩

-- Exact DeVos question as in FormalConjectures/Other/SandsSauerWoodrow.lean,
-- expanding its three predicates, without importing its conjectural theorem.
def OriginalQuestion : Prop :=
    ∀ {V C : Type} [Fintype V] [Nonempty V] (G : Digraph V) (c : V → V → C),
      IsTournament G →
      (¬ ∃ (n : ℕ) (p : Fin (n + 3) → V), Function.Injective p ∧
        (∀ i, G.Adj (p i) (p (i+1))) ∧ Function.Injective (fun i ↦ c (p i) (p (i+1)))) →
      ∃ v, ∀ w, MonoReachable G c v w

theorem refute_original_question : ¬ OriginalQuestion := by
  intro h
  exact no_monosource (h G col tournament no_rainbow_cycle)

end FCDeVos
