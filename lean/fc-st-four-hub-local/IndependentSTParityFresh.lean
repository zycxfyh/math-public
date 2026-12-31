import FCSTParityCountAudit

open FCSTParity

namespace IndependentSTParityFresh
universe u v

theorem literal_rotation {S : Type u} {L : Type v}
    (R : L → S → S → Prop) (symm : ∀ k a b, R k a b ↔ R k b a)
    (w u : S) (a b : L) (tail : List (L × S)) :
    endAt w (rotateSuffix b u tail) = u ∧
    (rotateSuffix b u tail).map Prod.snd = (u :: tail.map Prod.snd).reverse ∧
    (rotateSuffix b u tail).map Prod.fst = b :: (tail.map Prod.fst).reverse ∧
    (Legs R w (rotateSuffix b u tail) ↔
      R b w (endAt u tail) ∧ Legs R u tail) ∧
    rotateSuffix a (endAt u tail) (revFrom u tail) = (a, u) :: tail :=
  ⟨rotate_endpoint w u b tail, rotate_vertices b u tail,
    rotate_labels b u tail, rotate_legs R symm w u b tail, rotate_back a u tail⟩

theorem literal_second_closing {S : Type u} {Choice : S → Type v}
    (states : Finset S) (choices : ∀ p, Finset (Choice p))
    (he : ∀ p ∈ states, (choices p).card % 2 = 0)
    (closing : (Σ p, Choice p) → Prop) [DecidablePred closing]
    (rotate : (Σ p, Choice p) → (Σ p, Choice p))
    (hr : ∀ x ∈ (states.sigma choices).filter (fun y => ¬ closing y),
      rotate x ∈ (states.sigma choices).filter (fun y => ¬ closing y))
    (hi : ∀ x ∈ (states.sigma choices).filter (fun y => ¬ closing y),
      rotate (rotate x) = x)
    (hf : ∀ x ∈ (states.sigma choices).filter (fun y => ¬ closing y), rotate x ≠ x)
    (old : Σ p, Choice p) (hold : old ∈ (states.sigma choices).filter closing) :
    ∃ other ∈ (states.sigma choices).filter closing, other ≠ old :=
  exists_other_closing (states.sigma choices) closing
    (even_options states choices he) rotate hr hi hf old hold

#print axioms FCSTParity.endAt_append
#print axioms FCSTParity.revFrom_append
#print axioms FCSTParity.endAt_revFrom
#print axioms FCSTParity.revFrom_involution
#print axioms FCSTParity.revFrom_vertices
#print axioms FCSTParity.revFrom_labels
#print axioms FCSTParity.legs_append
#print axioms FCSTParity.legs_revFrom_iff
#print axioms FCSTParity.rotate_vertices
#print axioms FCSTParity.rotate_labels
#print axioms FCSTParity.rotate_endpoint
#print axioms FCSTParity.rotate_legs
#print axioms FCSTParity.rotate_back
#print axioms FCSTParityAudit.reversed_exact
#print axioms FCSTParityAudit.pivot_exact
#print axioms FCSTParityAudit.inverse_exact
#print axioms FCSTParity.paired_card_even
#print axioms FCSTParity.even_options
#print axioms FCSTParity.exists_other_closing
#print axioms FCSTParityCountAudit.concrete_pair
#print axioms FCSTParityCountAudit.concrete_second
#print axioms literal_rotation
#print axioms literal_second_closing
end IndependentSTParityFresh
