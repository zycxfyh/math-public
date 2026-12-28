/- Candidate; UNCOMPILED. Original plane lattice from Wilhelm
   arXiv:2608.27416v2 §2, and arXiv:2608.19414v1 §5/Appendix A.
   Encode each lattice element by its support of level-1 points. This is the
   reverse-inclusion lattice of closed supports, not a new tree semantics.
-/
import Mathlib.Tactic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Height3RawFamily
set_option autoImplicit false

namespace NCIHeight4
open NCIHeight3.Poset
noncomputable section
attribute [local instance] Classical.propDecidable

variable {X L : Type} [Fintype X] [DecidableEq X]

/-- The concrete affine plane plus selected marked pairs must instantiate
    these geometry facts; they are not assumed to be the NCI conclusion. -/
structure PlaneSupports (X L : Type) [Fintype X] [DecidableEq X] where
  p : Nat
  p_large : 2 < p
  plane_large : p < Fintype.card X
  line : L → Finset X
  line_card : ∀ l, (line l).card = p
  line_inter_small : ∀ l k, l ≠ k → (line l ∩ line k).card ≤ 1
  pairs : L → Finset (Finset X)
  pair_card : ∀ l e, e ∈ pairs l → e.card = 2
  pair_on_line : ∀ l e, e ∈ pairs l → e ⊆ line l

variable (G : PlaneSupports X L)

inductive IsClosed : Finset X → Prop
  | empty : IsClosed ∅
  | full : IsClosed Finset.univ
  | point (x : X) : IsClosed {x}
  | selected (l : L) (e : Finset X) (he : e ∈ G.pairs l) : IsClosed e
  | line (l : L) : IsClosed (G.line l)

abbrev Closed := {s : Finset X // IsClosed G s}

theorem small_closed (S : Finset X) (h : S.card ≤ 1) : IsClosed G S := by
  by_cases h0 : S.card = 0
  · have : S = ∅ := Finset.card_eq_zero.mp h0
    subst S
    exact .empty
  · have h1 : S.card = 1 := by omega
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp h1
    subst S
    exact .point x

theorem small_inter_closed {S T : Finset X} (hS : IsClosed G S) (hs : S.card ≤ 2) :
    IsClosed G (S ∩ T) := by
  by_cases h : S ⊆ T
  · rwa [Finset.inter_eq_left.mpr h]
  · have hn : S ∩ T ≠ S := fun he => h (Finset.inter_eq_left.mp he)
    have hp : S ∩ T ⊂ S :=
      Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left, hn⟩
    have hl : (S ∩ T).card < S.card := Finset.card_lt_card hp
    exact small_closed G _ (by omega)

/-- Finite intersections of these actual supports remain in the family.
    Distinct line intersections have at most one point; intersections with
    a selected pair cannot create an unselected two-point set. -/
theorem inter_closed {S T : Finset X} (hS : IsClosed G S) (hT : IsClosed G T) :
    IsClosed G (S ∩ T) := by
  cases hS with
  | empty => simpa using (IsClosed.empty : IsClosed G (∅ : Finset X))
  | full => simpa using hT
  | point x => exact small_inter_closed G (.point x) (by simp)
  | selected l e he =>
    exact small_inter_closed G (.selected l S he) (by rw [G.pair_card l S he])
  | line l =>
    cases hT with
    | empty => simpa using (IsClosed.empty : IsClosed G (∅ : Finset X))
    | full => simpa using (IsClosed.line l : IsClosed G (G.line l))
    | point x =>
      rw [Finset.inter_comm]
      exact small_inter_closed G (.point x) (by simp)
    | selected k e he =>
      rw [Finset.inter_comm]
      exact small_inter_closed G (.selected k T he) (by rw [G.pair_card k T he])
    | line k =>
      classical
      by_cases h : l = k
      · subst k
        simpa using (IsClosed.line l : IsClosed G (G.line l))
      · exact small_closed G _ (G.line_inter_small l k h)

noncomputable instance : Fintype (Closed G) := Fintype.ofFinite _

/-- Use actual Finset of common points, including empty-family full plane. -/
def common (F : Finset (Closed G)) : Finset X :=
  Finset.univ.filter (fun x => ∀ S ∈ F, x ∈ S.val)

theorem common_closed (F : Finset (Closed G)) : IsClosed G (common G F) := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    have he : common G ∅ = Finset.univ := by ext x; simp [common]
    rw [he]
    exact .full
  | @insert S F hn ih =>
    have he : common G (insert S F) = S.val ∩ common G F := by
      ext x
      simp [common]
    rw [he]
    exact inter_closed G S.property ih

def closure (S : Finset X) : Closed G :=
  ⟨common G (Finset.univ.filter (fun C : Closed G => S ⊆ C.val)),
    common_closed G _⟩

theorem subset_closure (S : Finset X) : S ⊆ (closure G S).val := by
  classical
  intro x hx
  simp only [closure, common, Finset.mem_filter, Finset.mem_univ, true_and]
  intro C hC
  exact hC hx

theorem closure_subset (S : Finset X) (C : Closed G) (h : S ⊆ C.val) :
    (closure G S).val ⊆ C.val := by
  classical
  intro x hx
  simp only [closure, common, Finset.mem_filter, Finset.mem_univ, true_and] at hx
  exact hx C (by simp [h])

theorem closure_eq_closed (C : Closed G) : closure G C.val = C := by
  apply Subtype.ext
  exact Finset.Subset.antisymm (closure_subset G _ C (fun _ a => a)) (subset_closure G _)

/-- Ordinary finite bounded poset, order reversed on level-1 supports. -/
def supportsOrder : AbstractFiniteBoundedPoset (Closed G) := by
  classical
  exact {
    elems := (Finset.univ : Finset (Closed G)).toList
    nodup := Finset.nodup_toList _
    complete := fun x => by simp
    bot := ⟨Finset.univ, .full⟩
    top := ⟨∅, .empty⟩
    le := fun S T => T.val ⊆ S.val
    refl := fun _ _ hx => hx
    antisymm := fun S T hST hTS => Subtype.ext (Finset.Subset.antisymm hTS hST)
    trans := fun _ _ _ hST hTU => Finset.Subset.trans hTU hST
    bot_le := fun _ => Finset.subset_univ _
    le_top := fun _ => Finset.empty_subset _
  }

def greatestLower (S T : Closed G) : Closed G := closure G (S.val ∪ T.val)
def leastUpper (S T : Closed G) : Closed G :=
  ⟨S.val ∩ T.val, inter_closed G S.property T.property⟩

/-- Actual binary meet and join, i.e. a finite lattice, with no appeal to an
    external lattice-existence assertion. -/
theorem meet_spec (S T : Closed G) :
    (supportsOrder G).le (greatestLower G S T) S ∧
    (supportsOrder G).le (greatestLower G S T) T ∧
    ∀ U, (supportsOrder G).le U S → (supportsOrder G).le U T →
      (supportsOrder G).le U (greatestLower G S T) := by
  change S.val ⊆ (closure G (S.val ∪ T.val)).val ∧
    T.val ⊆ (closure G (S.val ∪ T.val)).val ∧
    ∀ U : Closed G, S.val ⊆ U.val → T.val ⊆ U.val →
      (closure G (S.val ∪ T.val)).val ⊆ U.val
  refine ⟨Finset.Subset.trans Finset.subset_union_left (subset_closure G _),
    Finset.Subset.trans Finset.subset_union_right (subset_closure G _), ?_⟩
  intro U hS hT
  exact closure_subset G _ U (Finset.union_subset hS hT)

theorem join_spec (S T : Closed G) :
    (supportsOrder G).le S (leastUpper G S T) ∧
    (supportsOrder G).le T (leastUpper G S T) ∧
    ∀ U, (supportsOrder G).le S U → (supportsOrder G).le T U →
      (supportsOrder G).le (leastUpper G S T) U := by
  exact ⟨Finset.inter_subset_left, Finset.inter_subset_right,
    fun _ hS hT => Finset.subset_inter hS hT⟩

theorem allowed_card (S : Closed G) :
    S.val.card = 0 ∨ S.val.card = 1 ∨ S.val.card = 2 ∨
      S.val.card = G.p ∨ S.val.card = Fintype.card X := by
  obtain ⟨s, hs⟩ := S
  cases hs with
  | empty => simp
  | full => simp
  | point x => simp
  | selected l e he => exact Or.inr (Or.inr (Or.inl (G.pair_card l s he)))
  | line l => exact Or.inr (Or.inr (Or.inr (Or.inl (G.line_card l))))

def level (S : Closed G) : Nat :=
  if S.val.card ≤ 2 then S.val.card else if S.val.card ≤ G.p then 3 else 4

theorem level_le_four (S : Closed G) : level G S ≤ 4 := by
  unfold level
  split_ifs <;> omega

theorem strict_level (S T : Closed G)
    (h : (supportsOrder G).le S T) (hn : S ≠ T) :
    level G T < level G S := by
  change T.val ⊆ S.val at h
  have hv : T.val ≠ S.val := fun he => hn (Subtype.ext he.symm)
  have hs : T.val ⊂ S.val := Finset.ssubset_iff_subset_ne.mpr ⟨h,hv⟩
  have hc := Finset.card_lt_card hs
  have hp := G.p_large
  have hx := G.plane_large
  have ha := allowed_card G S
  have hb := allowed_card G T
  unfold level
  split_ifs <;> omega

theorem no_five_strict_edges (a b c d e f : Closed G) :
    ¬ (((supportsOrder G).le a b ∧ a ≠ b) ∧
      ((supportsOrder G).le b c ∧ b ≠ c) ∧
      ((supportsOrder G).le c d ∧ c ≠ d) ∧
      ((supportsOrder G).le d e ∧ d ≠ e) ∧
      ((supportsOrder G).le e f ∧ e ≠ f)) := by
  rintro ⟨hab,hbc,hcd,hde,hef⟩
  have h1 := strict_level G a b hab.1 hab.2
  have h2 := strict_level G b c hbc.1 hbc.2
  have h3 := strict_level G c d hcd.1 hcd.2
  have h4 := strict_level G d e hde.1 hde.2
  have h5 := strict_level G e f hef.1 hef.2
  have ha := level_le_four G a
  omega

/-- A selected pair gives an actual four-edge strict chain, so the result
    is sharp in the original strict-edge height convention. -/
theorem four_strict_edges (l : L) (e : Finset X) (he : e ∈ G.pairs l) :
    ∃ a b c d f : Closed G,
      ((supportsOrder G).le a b ∧ a ≠ b) ∧
      ((supportsOrder G).le b c ∧ b ≠ c) ∧
      ((supportsOrder G).le c d ∧ c ≠ d) ∧
      ((supportsOrder G).le d f ∧ d ≠ f) := by
  have hcard := G.pair_card l e he
  have hp := G.p_large
  have hx := G.plane_large
  have hline := G.line_card l
  have hpos : 0 < e.card := by omega
  obtain ⟨q, hq⟩ := Finset.card_pos.mp hpos
  let a : Closed G := ⟨Finset.univ, .full⟩
  let b : Closed G := ⟨G.line l, .line l⟩
  let c : Closed G := ⟨e, .selected l e he⟩
  let d : Closed G := ⟨{q}, .point q⟩
  let f : Closed G := ⟨∅, .empty⟩
  have na : a ≠ b := by
    intro h
    have hval := congrArg (fun S : Closed G => S.val.card) h
    simp [a,b,hline] at hval
    omega
  have nb : b ≠ c := by
    intro h
    have hval := congrArg (fun S : Closed G => S.val.card) h
    simp [b,c,hline,hcard] at hval
    omega
  have nc : c ≠ d := by
    intro h
    have hval := congrArg (fun S : Closed G => S.val.card) h
    simp [c,d,hcard] at hval
  have nd : d ≠ f := by
    intro h
    have hval := congrArg (fun S : Closed G => S.val.card) h
    simp [d,f] at hval
  exact ⟨a,b,c,d,f,⟨Finset.subset_univ _,na⟩,
    ⟨G.pair_on_line l e he,nb⟩,⟨Finset.singleton_subset_iff.mpr hq,nc⟩,
    ⟨Finset.empty_subset _,nd⟩⟩

/-- Each actual point defines a set of non-top lattice elements. Their union
    is the full universe; arbitrary intersections are exactly support-closure
    ideals. This is the concrete family presentation, not an abstract axiom. -/
abbrev Universe := {S : Closed G // S.val.Nonempty}
def familyMember (q : X) (S : Universe G) : Prop := q ∈ S.val.val
def ideal (C : Closed G) (S : Universe G) : Prop := C.val ⊆ S.val.val

theorem family_union (S : Universe G) : ∃ q, familyMember G q S := S.property

theorem intersection_is_ideal (F : Finset X) (S : Universe G) :
    (∀ q ∈ F, familyMember G q S) ↔ ideal G (closure G F) S := by
  constructor
  · intro h
    exact closure_subset G F S.val h
  · intro h q hq
    exact h (subset_closure G F hq)

theorem every_ideal_is_intersection (C : Closed G) (S : Universe G) :
    ideal G C S ↔ ∀ q ∈ C.val, familyMember G q S := Iff.rfl

end
end NCIHeight4
