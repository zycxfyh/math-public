/- Original intersection-lattice transfer:
   arXiv:2401.16210v1 §2, Fact 2.5, Def 2.6, Defs 3.1–3.2, Conj 3.4, §7.
   No tightness/fullness assumption; the underlying point type may be infinite.
   It is the union of the original family, so each point lies in a proper
   lattice member. The node list is the finite set of distinct intersections
   including the top union. Every pair has a node representing its intersection.
   These data are consequences of the definition of a nontrivial finite family.
   All lifting steps and the minimum-node property are proved below. -/
import Height3OriginalInterface
set_option autoImplicit false

namespace NCIHeight3.Poset

variable {α β : Type}

/-- The exact original inclusion-ordered interpretation of the finite nodes. -/
structure IntersectionPresentation (P : FiniteBoundedPoset α) (β : Type) where
  contains : α → β → Prop
  orderIff : ∀ v w, Le P v w ↔ (∀ x, contains v x → contains w x)
  topAll : ∀ x, contains P.top x
  meetClosed : ∀ v w, ∃ c, ∀ x, contains c x ↔ contains v x ∧ contains w x
  properCover : ∀ x, ∃ v, v ≠ P.top ∧ contains v x

theorem minimumOnList (P : FiniteBoundedPoset α) (S : IntersectionPresentation P β)
    (x : β) (xs : List α) :
    ∃ m, S.contains m x ∧ ∀ v ∈ xs, S.contains v x → Le P m v := by
  classical
  induction xs with
  | nil => exact ⟨P.top, S.topAll x, by simp⟩
  | cons a xs ih =>
    obtain ⟨m, hm, hmmin⟩ := ih
    by_cases ha : S.contains a x
    · obtain ⟨c, hc⟩ := S.meetClosed a m
      have hca : Le P c a := (S.orderIff c a).mpr (fun y hy => ((hc y).mp hy).1)
      have hcm : Le P c m := (S.orderIff c m).mpr (fun y hy => ((hc y).mp hy).2)
      refine ⟨c, (hc x).mpr ⟨ha, hm⟩, ?_⟩
      intro v hv hvx
      rcases List.mem_cons.mp hv with h | h
      · simpa [h] using hca
      · exact P.trans c m v hcm (hmmin v h hvx)
    · refine ⟨m, hm, ?_⟩
      intro v hv hvx
      rcases List.mem_cons.mp hv with h | h
      · exact False.elim (ha (h ▸ hvx))
      · exact hmmin v h hvx

noncomputable def minNode (P : FiniteBoundedPoset α)
    (S : IntersectionPresentation P β) (x : β) : α :=
  Classical.choose (minimumOnList P S x P.elems)

theorem minNodeSpec (P : FiniteBoundedPoset α)
    (S : IntersectionPresentation P β) (x : β) :
    S.contains (minNode P S x) x ∧
    ∀ v, S.contains v x → Le P (minNode P S x) v := by
  have h := Classical.choose_spec (minimumOnList P S x P.elems)
  exact ⟨h.1, fun v hv => h.2 v (P.complete v) hv⟩

/-- Point membership is the inverse image of its minimal node's principal
    downset incidence, i.e. the membership content of Fact 2.5. -/
theorem minNodeIff (P : FiniteBoundedPoset α)
    (S : IntersectionPresentation P β) (x : β) (v : α) :
    Le P (minNode P S x) v ↔ S.contains v x := by
  have h := minNodeSpec P S x
  exact ⟨fun hx => (S.orderIff _ _).mp hx x h.1, h.2 v⟩

theorem minNodeNeTop (P : FiniteBoundedPoset α)
    (S : IntersectionPresentation P β) (x : β) : minNode P S x ≠ P.top := by
  intro h
  obtain ⟨v, hv, hvx⟩ := S.properCover x
  have hl := (minNodeIff P S x v).mpr hvx
  rw [h] at hl
  exact hv (P.antisymm v P.top (P.le_top v) hl)

/-- Fact 2.5 in disjoint-fibre form, with no full/tight family assumption. -/
theorem fact25 (P : FiniteBoundedPoset α) (S : IntersectionPresentation P β)
    (x : β) (v : α) :
    S.contains v x ↔ ∃ u, Le P u v ∧ minNode P S x = u := by
  constructor
  · intro h
    exact ⟨minNode P S x, (minNodeIff P S x v).mpr h, rfl⟩
  · rintro ⟨u, hu, he⟩
    exact (minNodeIff P S x v).mp (he.symm ▸ hu)

theorem fibresDisjoint (P : FiniteBoundedPoset α)
    (S : IntersectionPresentation P β) {u v : α} (h : u ≠ v) :
    ∀ x, ¬ (minNode P S x = u ∧ minNode P S x = v) := by
  intro x hx
  exact h (hx.1.symm.trans hx.2)

/-- The original partial operations on actual point sets, not on their
    abstract cardinalities or incidence-count summaries. -/
inductive FamilyDaEvaluates (P : FiniteBoundedPoset α)
    (S : IntersectionPresentation P β) (mu : α → Int) :
    DaTree α → (β → Prop) → Prop
  | empty : FamilyDaEvaluates P S mu .empty (fun _ => False)
  | principal (v : α) (allowed : LeafAllowed P mu v) :
      FamilyDaEvaluates P S mu (.principal v) (S.contains v)
  | plus {l r : DaTree α} {A B : β → Prop}
      (left : FamilyDaEvaluates P S mu l A) (right : FamilyDaEvaluates P S mu r B)
      (disjoint : ∀ x, B x → ¬ A x) :
      FamilyDaEvaluates P S mu (.plus l r) (fun x => A x ∨ B x)
  | minus {l r : DaTree α} {A B : β → Prop}
      (left : FamilyDaEvaluates P S mu l A) (right : FamilyDaEvaluates P S mu r B)
      (contained : ∀ x, B x → A x) :
      FamilyDaEvaluates P S mu (.minus l r) (fun x => A x ∧ ¬ B x)

theorem familyDaPullback (P : FiniteBoundedPoset α) (S : IntersectionPresentation P β)
    (mu : α → Int) {t : DaTree α} {s : α → Bool}
    (h : DaEvaluates P mu t s) :
    FamilyDaEvaluates P S mu t (fun x => s (minNode P S x) = true) := by
  induction h with
  | empty =>
    have he : (fun _ : β => false = true) = (fun _ => False) := by
      funext x
      simp
    rw [he]
    exact .empty
  | principal v allowed =>
    have he : (fun x : β => P.leB (minNode P S x) v = true) = S.contains v := by
      funext x
      exact propext (minNodeIff P S x v)
    rw [he]
    exact .principal v allowed
  | @plus l r s t left right disjoint ihl ihr =>
    have he : (fun x : β => (s (minNode P S x) || t (minNode P S x)) = true) =
        (fun x => s (minNode P S x) = true ∨ t (minNode P S x) = true) := by
      funext x
      simp
    rw [he]
    exact .plus ihl ihr (fun x hx hy => by
      have hf := disjoint (minNode P S x) hx
      rw [hy] at hf
      contradiction)
  | @minus l r s t left right contained ihl ihr =>
    have he : (fun x : β => (s (minNode P S x) && !t (minNode P S x)) = true) =
        (fun x => s (minNode P S x) = true ∧ ¬ t (minNode P S x) = true) := by
      funext x
      cases h : t (minNode P S x) <;> simp [h]
    rw [he]
    exact .minus ihl ihr (fun x hx => contained (minNode P S x) hx)

/-- Original set-family NCI assertion, restricted only by the height-three
    condition of its finite intersection lattice; the witness is left-linear.
    No claim of a fixed polarity condition or the unbounded conjecture. -/
theorem height3IntersectionFamily [DecidableEq α] (P : FiniteBoundedPoset α)
    (height : HeightThree P) (S : IntersectionPresentation P β) :
    ∃ mu : α → Int, Mobius P mu ∧
      (∀ nu : α → Int, Mobius P nu → nu = mu) ∧
      ∃ tree : DaTree α, LeftLinearDa tree ∧
        FamilyDaEvaluates P S mu tree (fun _ => True) := by
  obtain ⟨mu, hm, huni, ⟨d, hlinear, hda⟩, _⟩ := height3OriginalDaAndToggle P height
  have hf := familyDaPullback P S mu hda
  have he : (fun x : β => target P (minNode P S x) = true) = (fun _ => True) := by
    funext x
    simp [target, minNodeNeTop P S x]
  rw [he] at hf
  exact ⟨mu, hm, huni, d, hlinear, hf⟩

#print axioms minimumOnList
#print axioms minNodeSpec
#print axioms minNodeIff
#print axioms minNodeNeTop
#print axioms fact25
#print axioms fibresDisjoint
#print axioms familyDaPullback
#print axioms height3IntersectionFamily

end NCIHeight3.Poset

