import Q810CounterexampleBase
import Q810Toggle

/-! Source-facing exact full Q810 Conjecture 1 refutation specification.
No proof bodies of targets; current stage freezes names/types and semantics. -/

namespace Q810.Counterexample
open SimpleGraph Finset
open scoped BigOperators

/-- Native finite retained connectivity (not an adjacency or path-length proxy). -/
def sameComp {V : Type*} (G : SimpleGraph V) (S : Finset V) (x y : V) : Prop :=
  ∃ hx : x ∈ S, ∃ hy : y ∈ S,
    (G.induce (S : Set V)).Reachable ⟨x,hx⟩ ⟨y,hy⟩

noncomputable def compSize {V : Type*} (G : SimpleGraph V) (S : Finset V) (x : V) : ℕ := by
  classical
  exact (S.filter (fun y => sameComp G S x y)).card

/-- Every vertex not fixed present/absent is independently retained with p=1/2;
implemented as exact finite rational uniform average. -/
noncomputable def condAvg {V : Type*} [Fintype V] [DecidableEq V]
    (present absent : Finset V) (f : Finset V → ℚ) : ℚ :=
  avg (Finset.univ \ (present ∪ absent)) (fun S => f (present ∪ S))

noncomputable def normDistance {V : Type*} [LinearOrder V] [Fintype V]
    (G H : SimpleGraph V) : ℚ :=
  (Q810.distance G H : ℚ)/(2:ℚ)^(Fintype.card V-2)

noncomputable def toggleExpected {V : Type*} [LinearOrder V] [Fintype V]
    (G : SimpleGraph V) (x y : V) : ℚ := by
  classical
  let K := if G.Adj x y then Q810.edgeToggle G x y else G
  exact condAvg {x,y} ∅ (fun S =>
    if sameComp K S x y then 0
    else (compSize K S x:ℚ)*(compSize K S y:ℚ))

/-- Exact metric identity for actual unordered separation queries. -/
def ToggleIdentityGoal : Prop :=
  ∀ n : ℕ, ∀ G : SimpleGraph (Fin n), ∀ x y : Fin n, x≠y →
    normDistance G (Q810.edgeToggle G x y) = toggleExpected G x y

/-- Carrier of two complete copies of the finite cover plus two singleton
interior vertices. Explicit labels from any finite equivalence to Fin. -/
abbrev Carrier (n : ℕ) := (Fin n ⊕ Fin n) ⊕ Fin 2
abbrev labelCount (n : ℕ) := Fintype.card (Carrier n)
abbrev Label (n : ℕ) := Fin (labelCount n)

noncomputable def labelEquiv (n : ℕ) : Carrier n ≃ Label n :=
  Fintype.equivFin (Carrier n)

noncomputable def leftLabel {n : ℕ} (x : Fin n) : Label n :=
  labelEquiv n (Sum.inl (Sum.inl x))
noncomputable def rightLabel {n : ℕ} (x : Fin n) : Label n :=
  labelEquiv n (Sum.inl (Sum.inr x))
noncomputable def midB (n : ℕ) : Label n :=
  labelEquiv n (Sum.inr 0)
noncomputable def midC (n : ℕ) : Label n :=
  labelEquiv n (Sum.inr 1)

noncomputable def attachments {n : ℕ} (Y : CoverData n) : SimpleGraph (Label n) :=
  Y.G.map leftLabel ⊔ Y.G.map rightLabel

noncomputable def graphG {n : ℕ} (Y : CoverData n) : SimpleGraph (Label n) :=
  attachments Y ⊔
    SimpleGraph.edge (leftLabel Y.root) (midB n) ⊔
    SimpleGraph.edge (midB n) (midC n) ⊔
    SimpleGraph.edge (midC n) (rightLabel Y.root)

noncomputable def graphH {n : ℕ} (Y : CoverData n) : SimpleGraph (Label n) :=
  attachments Y ⊔
    SimpleGraph.edge (leftLabel Y.root) (midC n) ⊔
    SimpleGraph.edge (midC n) (midB n) ⊔
    SimpleGraph.edge (midB n) (rightLabel Y.root)

noncomputable def core {n : ℕ} (Y : CoverData n) : Finset (Label n) :=
  {leftLabel Y.root,midB n,midC n,rightLabel Y.root}

noncomputable def rootMean {n : ℕ} (Y : CoverData n) : ℚ :=
  condAvg {Y.root} ∅ (fun S => (compSize Y.G S Y.root:ℚ))

/-- Must prove both bounds from actual cover and finite cavity results;
neither bound is a premise of the final counterexample. -/
def RootMeanGoal : Prop :=
  ∀ n : ℕ, ∀ Y : CoverData n, 25≤rootMean Y ∧ rootMean Y≤51

/-- Exact core distance including all nonempty retained private subsets,
and strict lower for every single edge toggle between core vertices. -/
def CoreDistanceGoal : Prop :=
  ∀ n : ℕ, ∀ Y : CoverData n,
    graphG Y ≠ graphH Y ∧
    normDistance (graphG Y) (graphH Y)=2*rootMean Y ∧
    ∀ x y : Label n, x∈core Y → y∈core Y → x≠y →
      2*rootMean Y < normDistance (graphG Y) (Q810.edgeToggle (graphG Y) x y)

/-- All noncore toggles, including addition to/within either attachment,
all existing private edges, all cross attachment pairs, all private vertices
and interior singletons. This is a required theorem, not a guard. -/
def PrivateToggleGoal : Prop :=
  ∀ n : ℕ, ∀ Y : CoverData n, ∀ x y : Label n, x≠y →
    ¬(x∈core Y ∧ y∈core Y) →
    2*rootMean Y < normDistance (graphG Y) (Q810.edgeToggle (graphG Y) x y)

/-- COMPLETE original counterexample, finite labelled graph on Fin n.
This compares one explicit H against EVERY single-edge neighbor of G.
No weighted, degree, girth, family, or competitor restriction in terminal. -/
def StrictCounterexampleGoal : Prop :=
  ∃ n : ℕ, 2≤n ∧ ∃ G H : SimpleGraph (Fin n), G≠H ∧
    ∀ x y : Fin n, x≠y →
      Q810.distance G H < Q810.distance G (Q810.edgeToggle G x y)

end Q810.Counterexample
