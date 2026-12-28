/-
UNCOMPILED candidate: native simultaneous arm-matching correspondence.
Imports the actual Mathlib-native pairing interface previously kernel-checked
in LovaszMatching. This is the algebraic/inverse matching transport promised
in the original CATALOG proof, with no new matching evaluator.
-/
import LovaszBasisShapes

namespace LovaszMin.BasisCatalog

open Classical
noncomputable section

variable {C : Type*} (G : SimpleGraph C) (A : Finset I) (q : I→C)

private theorem native_partner_unique {V : Type*} {H : SimpleGraph V}
    {Z : Finset V} {R : V→V→Prop} (hR : NativePairing H Z R)
    {u v w : V} (h1 : R u v) (h2 : R u w) : v=w := by
  obtain ⟨x,_,huniq⟩ := hR.2.2 u ((hR.2.1 _ _ h1).1)
  exact (huniq v h1).trans (huniq w h2).symm

private theorem other_arm_retained (k : I) (i : ArmIdx A) (b : Bool)
    (hi : i.val≠k) :
    (Sum.inr (i,b) : ExpandedV C A) ≠ expandedRoot A q k := by
  unfold expandedRoot
  split
  · intro h
    exact hi (congrArg Subtype.val (congrArg Prod.fst (Sum.inr.inj h)))
  · simp

private theorem middle_retained (k : I) (i : ArmIdx A) :
    (Sum.inr (i,true) : ExpandedV C A) ≠ expandedRoot A q k := by
  unfold expandedRoot
  split <;> simp

private theorem core_retained (k : I) (x : C) (hx : x≠q k) :
    (Sum.inl x : ExpandedV C A) ≠ expandedRoot A q k := by
  unfold expandedRoot
  split <;> simp [hx]

/-- Any arm whose leaf was not deleted has its outer edge in every
    matching of the restored original graph. -/
theorem native_arm_outer_forced (k : I) (i : ArmIdx A) (hi : i.val≠k)
    {R : ExpandedV C A → ExpandedV C A → Prop}
    (hR : NativePairing (expand G A q) {expandedRoot A q k} R) :
    R (.inr (i,false)) (.inr (i,true)) := by
  have hret : (Sum.inr (i,false) : ExpandedV C A) ∉
      ({expandedRoot A q k} : Finset (ExpandedV C A)) := by
    simpa using other_arm_retained A q k i false hi
  obtain ⟨v,hv,_⟩ := hR.2.2 _ hret
  have hadj := (hR.2.1 _ _ hv).2.2
  have he := (arm_root_neighbor G A q i v).mp hadj
  simpa [he] using hv

/-- In the removed-root arm, the inner edge is forced and the attachment
    is unavailable to any other edge of that matching. -/
theorem native_arm_inner_forced (k : I) (hk : k∈A)
    {R : ExpandedV C A → ExpandedV C A → Prop}
    (hR : NativePairing (expand G A q) {expandedRoot A q k} R) :
    R (.inr (⟨k,hk⟩,true)) (.inl (q k)) := by
  let i : ArmIdx A := ⟨k,hk⟩
  have hret : (Sum.inr (i,true) : ExpandedV C A) ∉
      ({expandedRoot A q k} : Finset (ExpandedV C A)) := by
    simpa using middle_retained A q k i
  obtain ⟨v,hv,_⟩ := hR.2.2 _ hret
  have hadj := (hR.2.1 _ _ hv).2.2
  rcases (arm_middle_neighbors G A q i v).mp hadj with rfl | rfl
  · exact hv
  · have hn := (hR.2.1 _ _ hv).2.1
    simp [expandedRoot,hk,i] at hn

private theorem core_pair_first_retained (k : I)
    {R : ExpandedV C A → ExpandedV C A → Prop}
    (hR : NativePairing (expand G A q) {expandedRoot A q k} R)
    {x y : C} (h : R (.inl x) (.inl y)) : x≠q k := by
  intro he
  subst x
  by_cases hk : k∈A
  · have hi := native_arm_inner_forced G A q k hk hR
    have hj := hR.1 _ _ hi
    have eq := native_partner_unique hR h hj
    cases eq
  · have hn := (hR.2.1 _ _ h).1
    simp [expandedRoot,hk] at hn

/-- Restrict a matching to the actual induced core. The deleted mark is
    transported from its original leaf to its unique attachment. -/
theorem restrict_arm_pairing (k : I)
    {R : ExpandedV C A → ExpandedV C A → Prop}
    (hR : NativePairing (expand G A q) {expandedRoot A q k} R) :
    NativePairing G {q k} (fun x y => R (.inl x) (.inl y)) := by
  refine ⟨?_,?_,?_⟩
  · intro x y h
    exact hR.1 _ _ h
  · intro x y h
    have hx := core_pair_first_retained G A q k hR h
    have hy := core_pair_first_retained G A q k hR (hR.1 _ _ h)
    exact ⟨by simpa using hx,by simpa using hy,(hR.2.1 _ _ h).2.2⟩
  · intro x hx
    have hx' : x≠q k := by simpa using hx
    have hxret : (Sum.inl x : ExpandedV C A) ∉
        ({expandedRoot A q k} : Finset (ExpandedV C A)) := by
      simpa using core_retained A q k x hx'
    obtain ⟨v,hv,huniq⟩ := hR.2.2 _ hxret
    rcases v with y | ⟨i,b⟩
    · exact ⟨y,hv,fun z hz => Sum.inl.inj (huniq (.inl z) hz)⟩
    · exfalso
      have h := (hR.2.1 _ _ hv).2.2
      change b=true ∧ x=q i.val at h
      obtain ⟨rfl,hxq⟩ := h
      by_cases hi : i.val=k
      · exact hx' (hxq.trans (congrArg q hi))
      · have hOuter := native_arm_outer_forced G A q k i hi hR
        have hInner := hR.1 _ _ hv
        have hOuter' := hR.1 _ _ hOuter
        have eq := native_partner_unique hR hInner hOuter'
        cases eq

/-- The inverse relation is explicitly assembled from the existing
    core pairing, the forced outer arms and the one inner arm if present. -/
def liftPair (A : Finset I) (q : I→C) (k : I) (R : C→C→Prop) :
    ExpandedV C A → ExpandedV C A → Prop
  | .inl u, .inl v => R u v
  | .inl u, .inr (i,b) => i.val=k ∧ b=true ∧ u=q k
  | .inr (i,b), .inl u => i.val=k ∧ b=true ∧ u=q k
  | .inr (i,b), .inr (j,c) => i=j ∧ i.val≠k ∧ b≠c

theorem lift_arm_pairing (k : I) {R : C→C→Prop}
    (hR : NativePairing G {q k} R) :
    NativePairing (expand G A q) {expandedRoot A q k} (liftPair A q k R) := by
  refine ⟨?_,?_,?_⟩
  · rintro (u|⟨i,b⟩) (v|⟨j,c⟩) h
    · exact hR.1 _ _ h
    · exact h
    · exact h
    · refine ⟨h.1.symm,?_,h.2.2.symm⟩
      rw [←h.1]; exact h.2.1
  · rintro (u|⟨i,b⟩) (v|⟨j,c⟩) h
    · obtain ⟨hu,hv,hadj⟩ := hR.2.1 _ _ h
      have hu' : u≠q k := by simpa using hu
      have hv' : v≠q k := by simpa using hv
      exact ⟨by simpa using core_retained A q k u hu',
        by simpa using core_retained A q k v hv',hadj⟩
    · obtain ⟨hj,rfl,hu⟩ := h
      have hk : k∈A := by simpa [hj] using j.property
      refine ⟨by simp [expandedRoot,hk],by simpa using middle_retained A q k j,?_⟩
      change true=true ∧ u=q j.val
      exact ⟨rfl,hu.trans (congrArg q hj).symm⟩
    · obtain ⟨hi,rfl,hv⟩ := h
      have hk : k∈A := by simpa [hi] using i.property
      refine ⟨by simpa using middle_retained A q k i,by simp [expandedRoot,hk],?_⟩
      change true=true ∧ v=q i.val
      exact ⟨rfl,hv.trans (congrArg q hi).symm⟩
    · obtain ⟨rfl,hi,hb⟩ := h
      exact ⟨by simpa using other_arm_retained A q k i b hi,
        by simpa using other_arm_retained A q k i c hi,⟨rfl,hb⟩⟩
  · rintro (u|⟨i,b⟩) hret
    · by_cases hu : u=q k
      · subst u
        have hk : k∈A := by
          by_contra hn
          exact hret (by simp [expandedRoot,hn])
        let i : ArmIdx A := ⟨k,hk⟩
        refine ⟨.inr (i,true),⟨rfl,rfl,rfl⟩,?_⟩
        rintro (v|⟨j,c⟩) hv
        · exact False.elim ((hR.2.1 _ _ hv).1 (by simp))
        · obtain ⟨hj,rfl,_⟩ := hv
          have he : j=i := Subtype.ext hj
          subst j
          rfl
      · obtain ⟨v,hv,huniq⟩ := hR.2.2 u (by simpa using hu)
        refine ⟨.inl v,hv,?_⟩
        rintro (w|⟨j,c⟩) hw
        · exact congrArg Sum.inl (huniq w hw)
        · exact False.elim (hu hw.2.2)
    · by_cases hi : i.val=k
      · have hk : k∈A := by simpa [hi] using i.property
        have hb : b=true := by
          cases b
          · exfalso
            apply hret
            have he : i=(⟨k,hk⟩ : ArmIdx A) := Subtype.ext hi
            simp [expandedRoot,hk,he]
          · rfl
        subst b
        refine ⟨.inl (q k),⟨hi,rfl,rfl⟩,?_⟩
        rintro (u|⟨j,c⟩) hu
        · exact congrArg Sum.inl hu.2.2
        · exact False.elim (hu.2.1 hi)
      · refine ⟨.inr (i,!b),⟨rfl,hi,by cases b <;> decide⟩,?_⟩
        rintro (u|⟨j,c⟩) hu
        · exact False.elim (hi hu.1)
        · obtain ⟨rfl,_,hbc⟩ := hu
          have hc : c= !b := by cases b <;> cases c <;> simp_all
          exact congrArg Sum.inr (Prod.ext rfl hc)

/-- This is the complete matching correspondence needed by compression.
    It uses the original native pairing theorem, hence can be converted
    to the actual Mathlib Subgraph.IsMatching formulation. -/
theorem native_expand_perfect_iff (k : I) :
    NativePerfect (expand G A q) {expandedRoot A q k} ↔
      NativePerfect G {q k} := by
  constructor
  · rintro ⟨R,hR⟩
    exact ⟨fun x y => R (.inl x) (.inl y),restrict_arm_pairing G A q k hR⟩
  · rintro ⟨R,hR⟩
    exact ⟨liftPair A q k R,lift_arm_pairing G A q k hR⟩

theorem native_expand_subgraphMatching_iff (k : I) :
    (∃ M : (expand G A q).Subgraph,
      M.verts = (↑({expandedRoot A q k} : Finset (ExpandedV C A)) : Set (ExpandedV C A))ᶜ ∧ M.IsMatching)
    ↔ (∃ M : G.Subgraph, M.verts = (↑({q k} : Finset C) : Set C)ᶜ ∧ M.IsMatching) := by
  exact (nativePerfect_iff_subgraphMatching (expand G A q) {expandedRoot A q k}).symm.trans
    ((native_expand_perfect_iff G A q k).trans (nativePerfect_iff_subgraphMatching G {q k}))

theorem native_expand_admissible_iff :
    NativeAdmissible (expand G A q) (fun k => {expandedRoot A q k})
      ↔ NativeAdmissible G (fun k => {q k}) := by
  constructor <;> intro h k
  · exact (native_expand_perfect_iff G A q k).mp (h k)
  · exact (native_expand_perfect_iff G A q k).mpr (h k)

theorem expand_remove_core (a b : C) :
    expand (nativeRemove G a b) A q =
      nativeRemove (expand G A q) (.inl a) (.inl b) := by
  ext u v
  rcases u with x|⟨i,c⟩ <;> rcases v with y|⟨j,d⟩ <;>
    simp [expand,expandedAdj,nativeRemove]

/-- Any core edge that could be removed while preserving the three
    matching obligations would lift to a removable original edge. -/
theorem native_expand_minimal_to_core
    (hm : NativeMinimal (expand G A q) (fun k => {expandedRoot A q k})) :
    NativeMinimal G (fun k => {q k}) := by
  intro a b hab
  obtain ⟨i,hi⟩ := hm (.inl a) (.inl b) hab
  refine ⟨i,fun h => hi ?_⟩
  rw [←expand_remove_core]
  exact (native_expand_perfect_iff (nativeRemove G a b) A q i).mpr h

#print axioms restrict_arm_pairing
#print axioms lift_arm_pairing
#print axioms native_expand_perfect_iff
#print axioms native_expand_subgraphMatching_iff
#print axioms native_expand_admissible_iff
#print axioms native_expand_minimal_to_core

end
end LovaszMin.BasisCatalog
