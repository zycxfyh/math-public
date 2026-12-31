/- STATIC CANDIDATE. The local no-backward-arc argument consumes actual
   cyclic edges and orbit traversal. The orbit and shortest closed-walk
   premises will be supplied by a separate original-graph bridge. -/
import FCSullivanCyclic
import Mathlib.Logic.Relation
namespace FCSullivanLocal

variable {W V : Type*}

/-- Once every cycle index is covered by one of two disjoint nonempty
    parts, the positive cyclic order has a transition from the first to
    the second. Only given orbit traversal is used. -/
theorem cyclic_boundary (s : W → W)
    (horbit : ∀ i j, Relation.ReflTransGen (fun a b => s a = b) i j)
    (A B : W → Prop) (hA : ∃ i, A i) (hB : ∃ j, B j)
    (hcover : ∀ i, A i ∨ B i) (hdis : ∀ i, A i → ¬ B i) :
    ∃ i, A i ∧ B (s i) := by
  obtain ⟨i,hi⟩ := hA
  obtain ⟨j,hj⟩ := hB
  by_contra h
  have hstep : ∀ k, A k → A (s k) := by
    intro k hk
    rcases hcover (s k) with ha | hb
    · exact ha
    · exact False.elim (h ⟨k,hk,hb⟩)
  have hclose (a b : W) (p : Relation.ReflTransGen (fun x y => s x = y) a b) :
      A a → A b := by
    intro ha
    induction p with
    | refl => exact ha
    | tail _ he ih => exact he ▸ hstep _ ih
  exact hdis j (hclose i j (horbit i j) hi) hj

/-- No arc from a vertex attached to the receiving side of C to a vertex
    attached to the sending side of C: their neighbor sets cover C,
    so either a triangle or a four-cycle would be created. -/
theorem no_backward_exterior_edge
    (R : V → V → Prop) (s : W → W) (c : W → V)
    (horbit : ∀ i j, Relation.ReflTransGen (fun v w => s v = w) i j)
    (hc : ∀ i, R (c i) (c (s i)))
    (h3 : ∀ a b d, R a b → R b d → R d a → False)
    (h4 : ∀ a b d e, R a b → R b d → R d e → R e a → False)
    (a b : V) (ha : ∃ i, R a (c i)) (hb : ∃ i, R (c i) b)
    (hcover : ∀ i, R a (c i) ∨ R (c i) b) : ¬ R b a := by
  intro hba
  have hdis : ∀ i, R a (c i) → ¬ R (c i) b := by
    intro i hai hbi
    exact h3 a (c i) b hai hbi hba
  obtain ⟨i,hai,hbi⟩ := cyclic_boundary s horbit
    (fun i => R a (c i)) (fun i => R (c i) b) ha hb hcover hdis
  exact h4 a (c i) (c (s i)) b hai (hc i) hbi hba

/-- No arbitrary-length path can return from a larger class to a smaller
    class once every arc is class-monotone. This is not bounded testing. -/
theorem reach_level_mono (R : V → V → Prop) (level : V → Nat)
    (hmono : ∀ x y, R x y → level x ≤ level y)
    {a b : V} (h : Relation.ReflTransGen R a b) : level a ≤ level b := by
  induction h with
  | refl => exact le_rfl
  | tail _ he ih => exact ih.trans (hmono _ _ he)

theorem mutual_reach_equal_level (R : V → V → Prop) (level : V → Nat)
    (hmono : ∀ x y, R x y → level x ≤ level y)
    {a b : V} (hab : Relation.ReflTransGen R a b)
    (hba : Relation.ReflTransGen R b a) : level a = level b :=
  Nat.le_antisymm (reach_level_mono R level hmono hab) (reach_level_mono R level hmono hba)

/-- The selected short-closing window has at least four vertices.
    At most three are non-neighbors of the exterior vertex. If every
    allowed adjacent vertex yields a forbidden short walk with the
    proposed arc (supplied by the graph bridge), that arc is impossible. -/
theorem impossible_mixed_cross [DecidableEq W] (R : V → V → Prop)
    (a b : V) (S N : Finset W) (hS : 4 ≤ S.card) (hN : N.card ≤ 3)
    (hshort : ∀ i ∈ S, i ∉ N → ¬ R a b) : ¬ R a b := by
  obtain ⟨i,hi,hni⟩ := window_has_neighbor S N hS hN
  exact hshort i hi hni

end FCSullivanLocal
