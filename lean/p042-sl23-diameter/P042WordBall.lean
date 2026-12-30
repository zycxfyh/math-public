/- NEW UNCOMPILED candidate, Lean 4.35.0 / Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679.
Generic true word-ball semantics for finite groups. No external solver or finite table trust. -/
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic
namespace SL23Research
section WordBall
variable {G : Type*} [Group G] [DecidableEq G]
def ball (S : Finset G) : ℕ → Finset G
  | 0 => {1}
  | r+1 => ball S r ∪ S.biUnion (fun s => (ball S r).image (fun x => s*x))
def Generates (S : Finset G) : Prop :=
  ∀ g : G, ∃ w : List G, (∀ x ∈ w, x ∈ S) ∧ w.prod = g
def Symmetric (S : Finset G) : Prop := ∀ g ∈ S, g⁻¹ ∈ S
def DiameterLE (S : Finset G) (r : ℕ) : Prop :=
  ∀ g : G, ∃ w : List G, (∀ x ∈ w, x ∈ S) ∧ w.prod = g ∧ w.length ≤ r
theorem one_mem_ball (S : Finset G) (r : ℕ) : 1 ∈ ball S r := by
  induction r with
  | zero => simp [ball]
  | succ r ih => exact Finset.mem_union_left _ ih
theorem ball_mono_set {S T : Finset G} (h : S ⊆ T) (r : ℕ) : ball S r ⊆ ball T r := by
  induction r with
  | zero => exact Finset.Subset.refl _
  | succ r ih =>
    intro x hx
    rw [ball] at hx ⊢
    rcases Finset.mem_union.mp hx with hb | hb
    · exact Finset.mem_union_left _ (ih hb)
    · obtain ⟨s,hs,hx⟩ := Finset.mem_biUnion.mp hb
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨s,h hs,Finset.mem_image.mpr ⟨y,ih hy,rfl⟩⟩)
theorem mem_ball_word (S : Finset G) (r : ℕ) (g : G) (h : g ∈ ball S r) :
    ∃ w : List G, (∀ x ∈ w, x ∈ S) ∧ w.prod = g ∧ w.length ≤ r := by
  induction r generalizing g with
  | zero =>
    have he : g=1 := by simpa [ball] using h
    exact ⟨[],by simp,by simpa using he.symm,by simp⟩
  | succ r ih =>
    rw [ball] at h
    rcases Finset.mem_union.mp h with hb | hb
    · obtain ⟨w,hw,hp,hl⟩ := ih g hb
      exact ⟨w,hw,hp,by omega⟩
    · obtain ⟨s,hs,hg⟩ := Finset.mem_biUnion.mp hb
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hg
      obtain ⟨w,hw,hp,hl⟩ := ih y hy
      refine ⟨s::w,?_,by simp [hp],by simp; omega⟩
      intro x hmem
      rcases List.mem_cons.mp hmem with rfl|hmem
      · exact hs
      · exact hw x hmem
theorem word_mem_ball (S : Finset G) (w : List G) (hw : ∀ x ∈ w, x ∈ S)
    (r : ℕ) (hr : w.length ≤ r) : w.prod ∈ ball S r := by
  induction w generalizing r with
  | nil => simpa using one_mem_ball S r
  | cons s w ih =>
    cases r with
    | zero => simp at hr
    | succ r =>
      have hs := hw s (by simp)
      have ht : ∀ x ∈ w, x ∈ S := fun x hx => hw x (List.mem_cons_of_mem _ hx)
      have hlen : w.length ≤ r := by simpa using hr
      have hmem := ih ht r hlen
      rw [ball]
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨s,hs,Finset.mem_image.mpr ⟨w.prod,hmem,by simp⟩⟩)
theorem diameter_iff_ball [Fintype G] (S : Finset G) (r : ℕ) :
    DiameterLE S r ↔ ball S r = Finset.univ := by
  constructor
  · intro h
    ext g
    obtain ⟨w,hw,hp,hl⟩ := h g
    rw [←hp]
    simp only [Finset.mem_univ,iff_true]
    exact word_mem_ball S w hw r hl
  · intro h g
    apply mem_ball_word S r g
    rw [h]
    simp
def pairSet (g h : G) : Finset G := {g,g⁻¹,h,h⁻¹}
theorem pairSet_subset {S : Finset G} (hs : Symmetric S) {g h : G}
    (hg : g ∈ S) (hh : h ∈ S) : pairSet g h ⊆ S := by
  intro x hx
  simp only [pairSet,Finset.mem_insert,Finset.mem_singleton] at hx
  rcases hx with rfl|rfl|rfl|rfl
  · exact hg
  · exact hs g hg
  · exact hh
  · exact hs h hh
theorem generated_preserves (S : Finset G) (gen : Generates S) (P : G → Prop)
    (h1 : P 1) (hmul : ∀ x y, P x → P y → P (x*y))
    (hS : ∀ x ∈ S,P x) (g : G) : P g := by
  obtain ⟨w,hw,rfl⟩ := gen g
  induction w with
  | nil => exact h1
  | cons x xs ih =>
    exact hmul x xs.prod (hS x (hw x (by simp)))
      (ih (fun y hy => hw y (List.mem_cons_of_mem _ hy)))
/-- The ordinary symmetric generating-set premise is literally
the native subgroup-closure premise. -/
def wordSubgroup (S : Finset G) (hs : Symmetric S) : Subgroup G where
  carrier := { g | ∃ w : List G, (∀ x ∈ w,x ∈ S) ∧ w.prod=g }
  one_mem' := ⟨[], by simp, rfl⟩
  mul_mem' := by
    rintro x y ⟨u,hu,rfl⟩ ⟨v,hv,rfl⟩
    refine ⟨u++v,?_,by simp⟩
    intro z hz
    rcases List.mem_append.mp hz with h|h
    · exact hu z h
    · exact hv z h
  inv_mem' := by
    rintro x ⟨w,hw,rfl⟩
    refine ⟨(w.map fun x => x⁻¹).reverse,?_, (List.prod_inv_reverse w).symm⟩
    intro z hz
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hz)
    exact hs x (hw x hx)
theorem generates_of_closure (S : Finset G) (hs : Symmetric S)
    (h : Subgroup.closure (S : Set G)=⊤) : Generates S := by
  intro g
  have hsub : Subgroup.closure (S : Set G) ≤ wordSubgroup S hs :=
    (Subgroup.closure_le (K:=wordSubgroup S hs)).mpr (fun x hx => ⟨[x],by simpa using hx,by simp⟩)
  have hg : g∈Subgroup.closure (S : Set G) := by rw [h]; trivial
  exact hsub hg
theorem closure_of_generates (S : Finset G) (h : Generates S) :
    Subgroup.closure (S : Set G)=⊤ := by
  apply top_unique
  intro g _
  exact generated_preserves S h (fun x=>x∈Subgroup.closure (S : Set G))
    (Subgroup.one_mem _) (fun x y hx hy=>Subgroup.mul_mem _ hx hy)
    (fun x hx=>Subgroup.subset_closure hx) g
end WordBall
end SL23Research

