/- UNCOMPILED. Reverse direction of Fact 2.5 for the concrete tight-family
   presentation: every non-top closed support is an actual point. Thus
   a legal expression on real sets yields a legal expression on the poset,
   preserving all guards. No left-linear restriction. -/
import Height4MobiusDraft
import Height4ObstructionDraft
set_option autoImplicit false

namespace NCIHeight4.Family
open NCIHeight3.Poset
open NCIHeight4
open NCIHeight4.Mobius (P)
noncomputable section
attribute [local instance] Classical.propDecidable
variable {X L : Type} [Fintype X] [DecidableEq X] (G : PlaneSupports X L)

def point (q : X) : Closed G := ⟨{q},.point q⟩

theorem nonempty_ne_top (C : Closed G) : C.val.Nonempty ↔ C ≠ (P G).top := by
  change C.val.Nonempty ↔ C ≠ (⟨∅,.empty⟩ : Closed G)
  constructor
  · intro h he
    have hz := congrArg Subtype.val he
    simpa [hz] using h
  · intro h
    by_contra hn
    apply h
    apply Subtype.ext
    exact Finset.not_nonempty_iff_eq_empty.mp hn

theorem exists_other (G' : PlaneSupports X L) (q : X) : ∃ r : X, r≠q := by
  have hc : 1 < (Finset.univ : Finset X).card := by
    rw [Finset.card_univ]
    have h := G'.p_large
    have hp := G'.plane_large
    omega
  obtain ⟨r,_,hr⟩ := Finset.exists_mem_ne hc q
  exact ⟨r,hr⟩

/-- Order reflection includes the top case: choose a singleton point of the
    universe avoiding a proposed nonempty support. -/
theorem ideal_order (S T : Closed G) :
    Le (P G) S T ↔ ∀ x : Universe G, ideal G S x → ideal G T x := by
  unfold P
  rw [reflectedLe]
  change T.val ⊆ S.val ↔ _
  constructor
  · intro h x hx
    exact Finset.Subset.trans h hx
  · intro h
    by_cases hs : S.val.Nonempty
    · exact h ⟨S,hs⟩ (fun _ ha => ha)
    · have he : S.val=∅ := Finset.not_nonempty_iff_eq_empty.mp hs
      intro q hq
      obtain ⟨r,hr⟩ := exists_other G q
      let x : Universe G := ⟨point G r,by simp [point]⟩
      have hS : ideal G S x := by simp [ideal,he]
      have hT := h x hS
      have hqr : q=r := Finset.mem_singleton.mp (hT hq)
      exact False.elim (hr hqr.symm)

def presentation : IntersectionPresentation (P G) (Universe G) where
  contains := ideal G
  orderIff := ideal_order G
  topAll := fun _ => Finset.empty_subset _
  meetClosed := by
    intro S T
    refine ⟨greatestLower G S T,?_⟩
    intro x
    constructor
    · intro h
      exact ⟨Finset.Subset.trans Finset.subset_union_left
        (Finset.Subset.trans (subset_closure G _) h),
        Finset.Subset.trans Finset.subset_union_right
        (Finset.Subset.trans (subset_closure G _) h)⟩
    · rintro ⟨hS,hT⟩
      exact closure_subset G _ x.val (Finset.union_subset hS hT)
  properCover := by
    intro x
    obtain ⟨q,hq⟩ := x.property
    refine ⟨point G q,(nonempty_ne_top G _).mp (by simp [point]),?_⟩
    exact Finset.singleton_subset_iff.mpr hq

theorem familyMember_is_principal (q : X) :
    familyMember G q = (presentation G).contains (point G q) := by
  funext x
  apply propext
  exact Finset.singleton_subset_iff.symm

theorem member_not_whole (q : X) : ∃ x : Universe G, ¬ familyMember G q x := by
  obtain ⟨r,hr⟩ := exists_other G q
  exact ⟨⟨point G r,by simp [point]⟩,by simp [familyMember,point,Ne.symm hr]⟩

/-- Extend a family state by false at the excluded top. -/
def state (A : Universe G → Prop) (C : Closed G) : Bool :=
  if h : C.val.Nonempty then decide (A ⟨C,h⟩) else false

theorem state_on_point (A : Universe G → Prop) (x : Universe G) :
    state G A x.val = true ↔ A x := by
  classical
  simp [state,x.property]

theorem state_principal (v : Closed G) (allowed : v ≠ (P G).top) :
    state G ((presentation G).contains v) = fun x => (P G).leB x v := by
  classical
  funext x
  apply Bool.eq_iff_iff.mpr
  by_cases h : x.val.Nonempty
  · change state G (ideal G v) x = true ↔ Le (P G) x v
    unfold P
    rw [reflectedLe]
    simp [state,h,ideal,supportsOrder]
  · have he : x=(P G).top := by
      apply Subtype.ext
      exact Finset.not_nonempty_iff_eq_empty.mp h
    change state G (ideal G v) x = true ↔ Le (P G) x v
    simp only [state,h,↓reduceDIte,Bool.false_eq_true,false_iff]
    intro hv
    rw [he] at hv
    exact allowed ((P G).antisymm v (P G).top ((P G).le_top v) hv)

theorem familyDaPushforward (mu : Closed G → Int)
    {d : DaTree (Closed G)} {A : Universe G → Prop}
    (h : FamilyDaEvaluates (P G) (presentation G) mu d A) :
    DaEvaluates (P G) mu d (state G A) := by
  classical
  induction h with
  | empty =>
    have hs : state G (fun _ => False) = (fun _ => false) := by
      funext x
      by_cases hx : x.val.Nonempty <;> simp [state,hx]
    rw [hs]
    exact .empty
  | principal v allowed =>
    rw [state_principal G v allowed.1]
    exact .principal v allowed
  | @plus l r A B hl hr guard ihl ihr =>
    have hs : state G (fun x => A x ∨ B x) =
        fun x => state G A x || state G B x := by
      funext x
      by_cases hx : x.val.Nonempty <;> simp [state,hx]
    rw [hs]
    refine .plus ihl ihr ?_
    intro x ht
    by_cases hx : x.val.Nonempty
    · have hb : B ⟨x,hx⟩ := by simpa [state,hx] using ht
      simp [state,hx,guard ⟨x,hx⟩ hb]
    · simp [state,hx] at ht
  | @minus l r A B hl hr guard ihl ihr =>
    have hs : state G (fun x => A x ∧ ¬ B x) =
        fun x => state G A x && !state G B x := by
      funext x
      by_cases hx : x.val.Nonempty <;> simp [state,hx]
    rw [hs]
    refine .minus ihl ihr ?_
    intro x ht
    by_cases hx : x.val.Nonempty
    · have hb : B ⟨x,hx⟩ := by simpa [state,hx] using ht
      simp [state,hx,guard ⟨x,hx⟩ hb]
    · simp [state,hx] at ht

theorem full_state_is_target : state G (fun _ => True) = target (P G) := by
  classical
  funext x
  by_cases h : x.val.Nonempty
  · simp [state,target,h,(nonempty_ne_top G _).mp h]
  · have he : x=(P G).top := by
      apply Subtype.ext
      exact Finset.not_nonempty_iff_eq_empty.mp h
    rw [show state G (fun _ => True) x = false from by simp [state,h]]
    simp [target,he]

/-- Transfers a real no-tree result to the exact original family operations.
    Every nonempty subfamily's intersection is a principal ideal by the
    earlier closure/is-ideal lemmas. -/
theorem no_family_expression (mu : Closed G → Int)
    (h : ¬ ∃ d : DaTree (Closed G), DaEvaluates (P G) mu d (target (P G))) :
    ¬ ∃ d : DaTree (Closed G),
      FamilyDaEvaluates (P G) (presentation G) mu d (fun _ => True) := by
  rintro ⟨d,hd⟩
  have he := familyDaPushforward G mu hd
  rw [full_state_is_target] at he
  exact h ⟨d,he⟩

end
end NCIHeight4.Family
