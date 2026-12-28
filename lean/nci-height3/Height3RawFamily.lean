/- This module constructs the underlying finite poset and intersection-family
   presentation from a raw finite list of arbitrary point predicates.  Equality,
   inclusion and membership may be noncomputable; classical reflection therefore
   imposes no decidability condition on the original mathematical sets.
   The point type is the union, and no original family member is the whole union
   (the non-trivial family convention of arXiv:2401.16210v1 §2).
   The finite list of distinct intersection predicates corresponds exactly to
   intersections of subfamilies with the empty subfamily interpreted as the union. -/
import Height3Intersection
set_option autoImplicit false

namespace NCIHeight3.Poset

variable {α β : Type}

noncomputable local instance arbitraryDecEq (γ : Type) : DecidableEq γ := Classical.typeDecidableEq γ

/-- Reflection from any ordinary finite proposition-valued bounded partial order. -/
structure AbstractFiniteBoundedPoset (α : Type) where
  elems : List α
  nodup : elems.Nodup
  complete : ∀ x, x ∈ elems
  bot : α
  top : α
  le : α → α → Prop
  refl : ∀ x, le x x
  antisymm : ∀ x y, le x y → le y x → x = y
  trans : ∀ x y z, le x y → le y z → le x z
  bot_le : ∀ x, le bot x
  le_top : ∀ x, le x top

noncomputable def reflectOrder (P : AbstractFiniteBoundedPoset α) :
    FiniteBoundedPoset α := by
  classical
  exact {
    elems := P.elems, nodup := P.nodup, complete := P.complete,
    bot := P.bot, top := P.top, leB := fun x y => decide (P.le x y),
    refl := fun x => decide_eq_true (P.refl x),
    antisymm := fun x y hxy hyx =>
      P.antisymm x y (of_decide_eq_true hxy) (of_decide_eq_true hyx),
    trans := fun x y z hxy hyz =>
      decide_eq_true (P.trans x y z (of_decide_eq_true hxy) (of_decide_eq_true hyz)),
    bot_le := fun x => decide_eq_true (P.bot_le x),
    le_top := fun x => decide_eq_true (P.le_top x)
  }

theorem reflectedLe (P : AbstractFiniteBoundedPoset α) (x y : α) :
    Le (reflectOrder P) x y ↔ P.le x y := by
  classical
  simp [Le, reflectOrder]

def AbstractHeightThree (P : AbstractFiniteBoundedPoset α) : Prop :=
  ∀ a b c d e, ¬ ((P.le a b ∧ a ≠ b) ∧
    (P.le b c ∧ b ≠ c) ∧ (P.le c d ∧ c ≠ d) ∧ (P.le d e ∧ d ≠ e))

theorem reflectedHeight (P : AbstractFiniteBoundedPoset α) :
    HeightThree (reflectOrder P) ↔ AbstractHeightThree P := by
  simp only [HeightThree, AbstractHeightThree, Lt, reflectedLe]

theorem abstractHeight3Original (P : AbstractFiniteBoundedPoset α)
    (height : AbstractHeightThree P) :
    let Q := reflectOrder P
    ∃ mu : α → Int, Mobius Q mu ∧
      (∀ nu : α → Int, Mobius Q nu → nu = mu) ∧
      (∃ d : DaTree α, LeftLinearDa d ∧ DaEvaluates Q mu d (target Q)) ∧
      (∃ vs : List α, OriginalToggle Q mu vs ∧
        ∀ x, toggleParity Q vs x = decide (x ≠ Q.top)) := by
  classical
  exact height3OriginalDaAndToggle (reflectOrder P) ((reflectedHeight P).mpr height)

section RawFamily

def allIntersections : List (β → Prop) → List (β → Prop)
  | [] => [fun _ => True]
  | f :: fs =>
    allIntersections fs ++ (allIntersections fs).map (fun g x => f x ∧ g x)

theorem topMemIntersections (fs : List (β → Prop)) :
    (fun _ => True) ∈ allIntersections fs := by
  induction fs with
  | nil => simp [allIntersections]
  | cons f fs ih =>
    exact List.mem_append.mpr (Or.inl ih)

theorem memberMemIntersections (fs : List (β → Prop)) {U : β → Prop}
    (hU : U ∈ fs) : U ∈ allIntersections fs := by
  induction fs with
  | nil => cases hU
  | cons f fs ih =>
    rcases List.mem_cons.mp hU with h | h
    · subst U
      apply List.mem_append.mpr
      apply Or.inr
      apply List.mem_map.mpr
      refine ⟨fun _ => True, topMemIntersections fs, ?_⟩
      funext x
      simp
    · exact List.mem_append.mpr (Or.inl (ih h))

theorem intersectionClosedMem (fs : List (β → Prop)) :
    ∀ U V, U ∈ allIntersections fs → V ∈ allIntersections fs →
      (fun x => U x ∧ V x) ∈ allIntersections fs := by
  induction fs with
  | nil =>
    intro U V hU hV
    have hu : U = fun _ => True := by simpa [allIntersections] using hU
    have hv : V = fun _ => True := by simpa [allIntersections] using hV
    subst U
    subst V
    simp [allIntersections]
  | cons f fs ih =>
    intro U V hU hV
    rcases List.mem_append.mp hU with hu | hu <;>
      rcases List.mem_append.mp hV with hv | hv
    · exact List.mem_append.mpr (Or.inl (ih U V hu hv))
    · obtain ⟨v, hv0, he⟩ := List.mem_map.mp hv
      subst V
      apply List.mem_append.mpr
      apply Or.inr
      apply List.mem_map.mpr
      refine ⟨fun x => U x ∧ v x, ih U v hu hv0, ?_⟩
      funext x
      apply propext
      constructor
      · intro h
        exact ⟨h.2.1, h.1, h.2.2⟩
      · intro h
        exact ⟨h.2.1, h.1, h.2.2⟩
    · obtain ⟨u, hu0, he⟩ := List.mem_map.mp hu
      subst U
      apply List.mem_append.mpr
      apply Or.inr
      apply List.mem_map.mpr
      refine ⟨fun x => u x ∧ V x, ih u V hu0 hv, ?_⟩
      funext x
      apply propext
      exact and_assoc.symm
    · obtain ⟨u, hu0, he⟩ := List.mem_map.mp hu
      obtain ⟨v, hv0, he'⟩ := List.mem_map.mp hv
      subst U
      subst V
      apply List.mem_append.mpr
      apply Or.inr
      apply List.mem_map.mpr
      refine ⟨fun x => u x ∧ v x, ih u v hu0 hv0, ?_⟩
      funext x
      apply propext
      constructor
      · intro h
        exact ⟨⟨h.1, h.2.1⟩, ⟨h.1, h.2.2⟩⟩
      · intro h
        exact ⟨h.1.1, h.1.2, h.2.2⟩

def allMembersMeet : List (β → Prop) → β → Prop
  | [] => fun _ => True
  | f :: fs => fun x => f x ∧ allMembersMeet fs x

theorem allMeetMemIntersections (fs : List (β → Prop)) :
    allMembersMeet fs ∈ allIntersections fs := by
  induction fs with
  | nil => simp [allMembersMeet, allIntersections]
  | cons f fs ih =>
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr
      ⟨allMembersMeet fs, ih, rfl⟩))

theorem allMeetIsLeast (fs : List (β → Prop)) :
    ∀ U, U ∈ allIntersections fs → ∀ x, allMembersMeet fs x → U x := by
  induction fs with
  | nil =>
    intro U hU x _
    have he : U = fun _ => True := by simpa [allIntersections] using hU
    simp [he]
  | cons f fs ih =>
    intro U hU x hx
    rcases List.mem_append.mp hU with h | h
    · exact ih U h x hx.2
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp h
      exact ⟨hx.1, ih u hu x hx.2⟩

/-- The native list can have duplicates when different subfamilies yield the
    same intersection; extract a duplicate-free finite enumeration. -/
theorem nodupEnum (xs : List α) : ∃ ys : List α, ys.Nodup ∧
    ∀ x, x ∈ ys ↔ x ∈ xs := by
  classical
  induction xs with
  | nil => exact ⟨[], List.nodup_nil, by simp⟩
  | cons a xs ih =>
    obtain ⟨ys, hnd, hmem⟩ := ih
    by_cases h : a ∈ ys
    · refine ⟨ys, hnd, ?_⟩
      intro x
      rw [List.mem_cons, ← hmem]
      constructor
      · exact Or.inr
      · rintro (rfl | hx)
        · exact h
        · exact hx
    · refine ⟨a :: ys, List.nodup_cons.mpr ⟨h, hnd⟩, ?_⟩
      intro x
      simp only [List.mem_cons, hmem]

abbrev IntersectionNode (fs : List (β → Prop)) :=
  { U : β → Prop // U ∈ allIntersections fs }

noncomputable def nodeEnumeration (fs : List (β → Prop)) : List (IntersectionNode fs) :=
  Classical.choose (nodupEnum (allIntersections fs).attach)

theorem nodeEnumerationNodup (fs : List (β → Prop)) :
    (nodeEnumeration fs).Nodup :=
  (Classical.choose_spec (nodupEnum (allIntersections fs).attach)).1

theorem nodeEnumerationComplete (fs : List (β → Prop)) (u : IntersectionNode fs) :
    u ∈ nodeEnumeration fs :=
  ((Classical.choose_spec (nodupEnum (allIntersections fs).attach)).2 u).mpr
    (List.mem_attach _ u)

noncomputable def rawAbstractPoset (fs : List (β → Prop)) :
    AbstractFiniteBoundedPoset (IntersectionNode fs) where
  elems := nodeEnumeration fs
  nodup := nodeEnumerationNodup fs
  complete := nodeEnumerationComplete fs
  bot := ⟨allMembersMeet fs, allMeetMemIntersections fs⟩
  top := ⟨fun _ => True, topMemIntersections fs⟩
  le u v := ∀ x, u.val x → v.val x
  refl _ _ hx := hx
  antisymm u v huv hvu := Subtype.ext (funext (fun x => propext ⟨huv x, hvu x⟩))
  trans _ _ _ huv hvw x hx := hvw x (huv x hx)
  bot_le u x hx := allMeetIsLeast fs u.val u.property x hx
  le_top _ _ _ := trivial

noncomputable def rawIntersectionPoset (fs : List (β → Prop)) :
    FiniteBoundedPoset (IntersectionNode fs) :=
  reflectOrder (rawAbstractPoset fs)

/-- Height in the original inclusion order: no chain of four strict edges. -/
def RawIntersectionHeightThree (fs : List (β → Prop)) : Prop :=
  AbstractHeightThree (rawAbstractPoset fs)

noncomputable def rawIntersectionPresentation (fs : List (β → Prop))
    (cover : ∀ x, ∃ U ∈ fs, U x)
    (nontrivial : ∀ U ∈ fs, U ≠ fun _ => True) :
    IntersectionPresentation (rawIntersectionPoset fs) β := by
  refine {
    contains := Subtype.val,
    orderIff := fun u v => reflectedLe (rawAbstractPoset fs) u v,
    topAll := fun _ => trivial,
    meetClosed := ?_,
    properCover := ?_
  }
  · intro u v
    exact ⟨⟨fun x => u.val x ∧ v.val x,
      intersectionClosedMem fs u.val v.val u.property v.property⟩,
      fun _ => Iff.rfl⟩
  · intro x
    obtain ⟨u, hu, hux⟩ := cover x
    refine ⟨⟨u, memberMemIntersections fs hu⟩, ?_, hux⟩
    intro he
    exact nontrivial u hu (congrArg Subtype.val he)

/-- The original finite non-trivial family NCI statement at height at most
    three, with Point type equal to the union (it can be an infinite type).
    The intersections and the exact complete finite poset enumeration are
    built from the input list, not assumed as extra data. -/
theorem height3RawFamily (fs : List (β → Prop))
    (cover : ∀ x, ∃ U ∈ fs, U x)
    (nontrivial : ∀ U ∈ fs, U ≠ fun _ => True)
    (height : RawIntersectionHeightThree fs) :
    let P := rawIntersectionPoset fs
    let S := rawIntersectionPresentation fs cover nontrivial
    ∃ mu : IntersectionNode fs → Int, Mobius P mu ∧
      (∀ nu : IntersectionNode fs → Int, Mobius P nu → nu = mu) ∧
      ∃ tree : DaTree (IntersectionNode fs), LeftLinearDa tree ∧
        FamilyDaEvaluates P S mu tree (fun _ => True) := by
  classical
  exact height3IntersectionFamily (rawIntersectionPoset fs)
    ((reflectedHeight (rawAbstractPoset fs)).mpr height)
    (rawIntersectionPresentation fs cover nontrivial)

end RawFamily

#print axioms reflectedLe
#print axioms reflectedHeight
#print axioms abstractHeight3Original
#print axioms topMemIntersections
#print axioms memberMemIntersections
#print axioms intersectionClosedMem
#print axioms allMeetMemIntersections
#print axioms allMeetIsLeast
#print axioms nodupEnum
#print axioms nodeEnumerationNodup
#print axioms nodeEnumerationComplete
#print axioms rawIntersectionPresentation
#print axioms height3RawFamily
end NCIHeight3.Poset

