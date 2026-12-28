/- Exact subfamily interpretation and ambient-universe corollary.
   Nontriviality follows the original paper: no member equals the union.
   The original finite family may consist of infinite sets. -/
import Height3RawFamily
set_option autoImplicit false

namespace NCIHeight3.Poset
variable {β : Type}
noncomputable local instance ambientDecEq (γ : Type) : DecidableEq γ := Classical.typeDecidableEq γ

theorem intersectionSubfamily (fs : List (β → Prop)) (U : β → Prop) :
    U ∈ allIntersections fs ↔
      ∃ sub : List (β → Prop), sub.Sublist fs ∧ U = allMembersMeet sub := by
  induction fs generalizing U with
  | nil =>
    constructor
    · intro h
      exact ⟨[], .slnil, by simpa [allIntersections, allMembersMeet] using h⟩
    · rintro ⟨sub, h, rfl⟩
      have he : sub = [] := List.sublist_nil.mp h
      simp [he, allIntersections, allMembersMeet]
  | cons f fs ih =>
    constructor
    · intro h
      rcases List.mem_append.mp h with h | h
      · obtain ⟨sub, hs, he⟩ := (ih U).mp h
        exact ⟨sub, .cons f hs, he⟩
      · obtain ⟨v, hv, he⟩ := List.mem_map.mp h
        obtain ⟨sub, hs, hv'⟩ := (ih v).mp hv
        subst v
        exact ⟨f :: sub, .cons_cons f hs, he.symm⟩
    · rintro ⟨sub, hs, rfl⟩
      cases hs with
      | cons a h =>
        exact List.mem_append.mpr (Or.inl ((ih (allMembersMeet sub)).mpr ⟨sub,h,rfl⟩))
      | cons_cons a h =>
        apply List.mem_append.mpr
        apply Or.inr
        apply List.mem_map.mpr
        refine ⟨_, (ih _).mpr ⟨_, h, rfl⟩, rfl⟩

def UnionPoint (fs : List (β → Prop)) :=
  { x : β // ∃ U ∈ fs, U x }

def restrictFamily (fs : List (β → Prop)) : List (UnionPoint fs → Prop) :=
  fs.map (fun U x => U x.val)

theorem restrictedCover (fs : List (β → Prop)) :
    ∀ x : UnionPoint fs, ∃ U ∈ restrictFamily fs, U x := by
  intro x
  obtain ⟨u, hu, hux⟩ := x.property
  exact ⟨fun y => u y.val, List.mem_map.mpr ⟨u, hu, rfl⟩, hux⟩

/-- No listed set equals the full union. Expressed in the original ambient
    universe as a point in the union which that member omits. -/
def AmbientNontrivial (fs : List (β → Prop)) : Prop :=
  ∀ u ∈ fs, ∃ x : β, (∃ v ∈ fs, v x) ∧ ¬ u x

theorem restrictedNontrivial (fs : List (β → Prop)) (h : AmbientNontrivial fs) :
    ∀ U ∈ restrictFamily fs, U ≠ fun _ => True := by
  intro U hU he
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hU
  obtain ⟨x, hx, hnot⟩ := h u hu
  have htrue := congrFun he (⟨x, hx⟩ : UnionPoint fs)
  exact hnot (htrue.mpr trivial)

/-- Fully quantified original NCI for arbitrary ambient points and finite
    nontrivial set families whose intersection lattice has at most three
    strict edges in any chain; every right child of the constructed tree
    is a leaf. The represented result is exactly the point union. -/
theorem height3AmbientFamily (fs : List (β → Prop)) (nt : AmbientNontrivial fs)
    (height : RawIntersectionHeightThree (restrictFamily fs)) :
    let r := restrictFamily fs
    let P := rawIntersectionPoset r
    let S := rawIntersectionPresentation r (restrictedCover fs) (restrictedNontrivial fs nt)
    ∃ mu : IntersectionNode r → Int, Mobius P mu ∧
      (∀ nu : IntersectionNode r → Int, Mobius P nu → nu = mu) ∧
      ∃ tree : DaTree (IntersectionNode r), LeftLinearDa tree ∧
        FamilyDaEvaluates P S mu tree (fun _ => True) := by
  -- Elaboration in the conclusion supplies a classical DecidableEq instance,
  -- independent of any computability requirement on the input sets.
  classical
  exact height3RawFamily (restrictFamily fs) (restrictedCover fs)
    (restrictedNontrivial fs nt) height

#print axioms intersectionSubfamily
#print axioms restrictedCover
#print axioms restrictedNontrivial
#print axioms height3AmbientFamily
end NCIHeight3.Poset

