/- Exact five-colour sharpness fixture for local strict cycle bound.
   Arbitrary-length same-colour nonreach certified by invariant, not BFS bound. -/
import FCSSWFiveGraph

namespace FCSSWFiveAudit
open FCSSWStrictCycle FCSSWFiveChecks

def fixture : Digraph (Fin 5) where
  Adj u v := v=u+1 ∨ v=u+2

instance : DecidableRel fixture.Adj := fun u v =>
  inferInstanceAs (Decidable (v=u+1 ∨ v=u+2))

def colour (u v : Fin 5) : Fin 5 := if v=u+1 then u+1 else u

theorem fixture_tournament : TournamentLiteral fixture := by
  refine ⟨?_,?_⟩ <;> decide

theorem fixture_no_rainbow : ¬ HasRainbowTriangle fixture colour := by
  rintro ⟨a,b,d,ha,hb,hd,h1,h2,h3,h4,h5,h6⟩
  have hn : ∀ x y z : Fin 5, fixture.Adj x y → fixture.Adj y z →
      fixture.Adj z x → colour x y=colour y z ∨ colour y z=colour z x ∨
        colour z x=colour x y := by decide
  rcases hn a b d h1 h2 h3 with h|h|h
  · exact h4 h
  · exact h5 h
  · exact h6 h

def ReachSet (u k w : Fin 5) : Prop :=
  w=u ∨ (u=k+4 ∧ (w=k ∨ w=k+2)) ∨ (u=k ∧ w=k+2)

instance (u k w : Fin 5) : Decidable (ReachSet u k w) := by
  unfold ReachSet
  infer_instance

theorem reach_self : ∀ u k, ReachSet u k u := by decide
theorem reach_closed : ∀ u k a b : Fin 5, ReachSet u k a →
    fixture.Adj a b → colour a b=k → ReachSet u k b := by decide
theorem reach_misses : ∀ u k : Fin 5, ¬ ReachSet u k (u+4) := by decide

theorem fixture_no_reach_prev (u : Fin 5) :
    ¬ MonoReachable fixture colour u (u+4) := by
  rintro ⟨k,h⟩
  have aux : ∀ w, Relation.ReflTransGen
      (fun a b => fixture.Adj a b ∧ colour a b=k) u w → ReachSet u k w := by
    intro w hw
    induction hw with
    | refl => exact reach_self u k
    | tail _ he ih => exact reach_closed _ _ _ _ ih he.1 he.2
  exact reach_misses u k (aux _ h)

theorem fixture_asym_five : ∀ i : Fin 5, AsymmetricMono fixture colour i (i+1) := by
  intro i
  have hadj : ∀ i : Fin 5, fixture.Adj i (i+1) := by decide
  have tab : ∀ i : Fin 5, (i+1)+4=i := by decide
  refine ⟨arc_mono (hadj i),?_⟩
  simpa only [tab i] using fixture_no_reach_prev (i+1)

theorem fixture_no_monosource : ¬ ∃ v : Fin 5, ∀ w, MonoReachable fixture colour v w := by
  rintro ⟨v,hv⟩
  exact fixture_no_reach_prev v (hv (v+4))

-- Actual ambient arbitrary vertices, not only a five-vertex graph.
theorem literal_three_colour_local {V : Type} (G : Digraph V) (c : V → V → Fin 3)
    (hT : TournamentLiteral G) (hNR : ¬ HasRainbowTriangle G c)
    (v : Fin 5 → V) (hinj : Function.Injective v) :
    ¬ (∀ i, MonoReachable G c (v i) (v (i+1)) ∧
      ¬ MonoReachable G c (v (i+1)) (v i)) :=
  no_asym_five_fin_three hT c hNR v hinj

example : colour 0 1=1 := by decide
example : colour 0 2=0 := by decide
example : Back3 (maskOf 1) 0 1 7 := by decide

end FCSSWFiveAudit

#print axioms FCSSWStrictCycle.asymmetric_iff_strict
#print axioms FCSSWStrictCycle.no_asym_three_cycle
#print axioms FCSSWStrictCycle.no_asym_four_cycle
#print axioms FCSSWFiveChecks.mask_normalize
#print axioms FCSSWFiveChecks.no_mask_1
#print axioms FCSSWFiveChecks.no_mask_3
#print axioms FCSSWFiveChecks.no_mask_5
#print axioms FCSSWFiveChecks.no_mask_7
#print axioms FCSSWFiveChecks.no_mask_11
#print axioms FCSSWFiveChecks.no_mask_15
#print axioms FCSSWFiveChecks.no_mask_31
#print axioms FCSSWFiveChecks.forward_five_colours
#print axioms FCSSWStrictCycle.actual_five_checks
#print axioms FCSSWStrictCycle.strict_five_colour_embedding
#print axioms FCSSWStrictCycle.asym_five_needs_five_colours
#print axioms FCSSWStrictCycle.no_asym_five_of_at_most_four
#print axioms FCSSWStrictCycle.no_asym_five_fin_three
#print axioms FCSSWFiveAudit.fixture_tournament
#print axioms FCSSWFiveAudit.fixture_no_rainbow
#print axioms FCSSWFiveAudit.fixture_asym_five
#print axioms FCSSWFiveAudit.fixture_no_monosource
#print axioms FCSSWFiveAudit.literal_three_colour_local
