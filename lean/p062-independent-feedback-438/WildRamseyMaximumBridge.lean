import WildRamseySameColour
import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.Data.Nat.Find

namespace WildRamseyMaximumBridge
open Classical WildRamseyOrderedBlocks WildRamseySameColour
noncomputable section
variable {X Y : Type*} [Fintype X] [DecidableEq X]

def EdgeCount (M : (SimpleGraph.completeGraph X).Subgraph) : ℕ := by
  classical
  letI : Fintype M.verts := Fintype.ofFinite _
  exact M.coe.edgeFinset.card

theorem twice_edges (M : (SimpleGraph.completeGraph X).Subgraph)
    (hm : M.IsMatching) : 2 * EdgeCount M = Nat.card M.verts := by
  classical
  letI : Fintype M.verts := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card]
  unfold EdgeCount
  rw [← M.coe.sum_degrees_eq_twice_card_edges]
  calc
    _ = ∑ _x : M.verts,(1 : ℕ) := by
      apply Finset.sum_congr rfl
      intro x _
      apply (@SimpleGraph.degree_eq_one_iff_existsUnique_adj M.verts M.coe x
        (Subtype.fintype (Membership.mem (M.coe.neighborSet x)))).mpr
      obtain ⟨y,hy,huniq⟩ := hm x.property
      exact ⟨⟨y,hy.snd_mem⟩,hy,fun z hz=>Subtype.ext (huniq z.val hz)⟩
    _ = _ := by simp

def Maximum (M : (SimpleGraph.completeGraph X).Subgraph) : Prop :=
  M.IsMatching ∧ ∀ N : (SimpleGraph.completeGraph X).Subgraph,
    N.IsMatching → EdgeCount N ≤ EdgeCount M

def MaxSupport (M : (SimpleGraph.completeGraph X).Subgraph) : Prop :=
  M.IsMatching ∧ ∀ N : (SimpleGraph.completeGraph X).Subgraph,
    N.IsMatching → Nat.card N.verts ≤ Nat.card M.verts

theorem maximum_iff_support (M : (SimpleGraph.completeGraph X).Subgraph) :
    Maximum M ↔ MaxSupport M := by
  constructor
  · rintro ⟨hm,hh⟩
    refine ⟨hm,?_⟩
    intro N hn
    have h := hh N hn
    rw [← twice_edges N hn,← twice_edges M hm]
    omega
  · rintro ⟨hm,hh⟩
    refine ⟨hm,?_⟩
    intro N hn
    have h := hh N hn
    rw [← twice_edges N hn,← twice_edges M hm] at h
    omega

theorem support_le (M : (SimpleGraph.completeGraph X).Subgraph) :
    Nat.card M.verts ≤ Fintype.card X := by
  classical
  letI : Fintype M.verts := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card]
  exact Fintype.card_le_of_injective (fun x : M.verts=>x.val) Subtype.val_injective

theorem perfect_maximum (M : (SimpleGraph.completeGraph X).Subgraph)
    (hm : M.IsPerfectMatching) : Maximum M := by
  classical
  letI : Fintype M.verts := Fintype.ofFinite _
  apply (maximum_iff_support M).mpr
  refine ⟨hm.1,?_⟩
  intro N hn
  have hc : Nat.card M.verts = Fintype.card X := by
    rw [Nat.card_eq_fintype_card,←Set.toFinset_card]
    exact hm.2.card_verts
  rw [hc]
  exact support_le N

theorem maximum_exists : ∃ M : (SimpleGraph.completeGraph X).Subgraph,Maximum M := by
  classical
  let P (j : ℕ) := ∃ M : (SimpleGraph.completeGraph X).Subgraph,
      M.IsMatching ∧ Nat.card M.verts=j
  let M0 : (SimpleGraph.completeGraph X).Subgraph := ⊥
  have hm0 : M0.IsMatching := by
    intro v hv
    simp [M0] at hv
  have hp0 : P (Nat.card M0.verts) := ⟨M0,hm0,rfl⟩
  obtain ⟨M,hm,hc⟩ := Nat.findGreatest_spec (support_le M0) hp0
  refine ⟨M,(maximum_iff_support M).mpr ⟨hm,?_⟩⟩
  intro N hn
  rw [hc]
  exact Nat.le_findGreatest (support_le N) (show P (Nat.card N.verts) from ⟨N,hn,rfl⟩)

/-- This is a native subgraph matching, with every vertex saturated. -/
def mateMatching (p : X→X) (hi : Function.Involutive p) (hn : ∀x,p x≠x) :
    (SimpleGraph.completeGraph X).Subgraph where
  verts := Set.univ
  Adj x y := p x=y
  adj_sub := by
    intro x y h
    apply (SimpleGraph.top_adj x y).mpr
    intro hxy
    exact hn x (h.trans hxy.symm)
  edge_vert := by intro x y h; exact Set.mem_univ x
  symm := ⟨fun x y h => by rw [←h,hi x]⟩

theorem mate_perfect (p : X→X) (hi : Function.Involutive p) (hn : ∀x,p x≠x) :
    (mateMatching p hi hn).IsPerfectMatching := by
  apply SimpleGraph.Subgraph.isPerfectMatching_iff.mpr
  intro x
  exact ⟨p x,rfl,fun y h=>Eq.symm (show p x=y from h)⟩

theorem mate_maximum (p : X→X) (hi : Function.Involutive p) (hn : ∀x,p x≠x) :
    Maximum (mateMatching p hi hn) :=
  perfect_maximum _ (mate_perfect p hi hn)

def augGraph {k : ℕ} (M : (SimpleGraph.completeGraph X).Subgraph)
    (c : X→X→Fin k) (hc : ∀x y,c x y=c y x) (i : Fin k) : SimpleGraph X where
  Adj x y := x≠y ∧ (c x y=i ∨ M.Adj x y)
  symm := ⟨fun x y h=>⟨h.1.symm,h.2.elim (fun p=>Or.inl ((hc x y).symm.trans p))
    (fun p=>Or.inr p.symm)⟩⟩
  loopless := ⟨fun _ h=>h.1 rfl⟩

def WildRamseyAt (H : SimpleGraph Y) (k n : ℕ) : Prop :=
  ∀ M : (SimpleGraph.completeGraph (Fin n)).Subgraph,Maximum M →
    ∀ c : Fin n→Fin n→Fin k,∀ hc : ∀x y,c x y=c y x,
      ∃ i : Fin k,Embeds H (augGraph M c hc i)

theorem ordinary_to_wild (H : SimpleGraph Y) (k n : ℕ)
    (hr : RamseyAt H k n) : WildRamseyAt H k n := by
  intro M hm c hc
  obtain ⟨i,f,hf,ha⟩ := hr c hc
  exact ⟨i,f,hf,fun x y h=>⟨(ha x y h).1,Or.inl (ha x y h).2⟩⟩

/-- Copy monotonicity is independent of the particular maximum matching. -/
theorem wild_mono_copy {Z : Type*} (H : SimpleGraph Y) (J : SimpleGraph Z)
    (he : Embeds H J) (k n : ℕ) (hJ : WildRamseyAt J k n) :
    WildRamseyAt H k n := by
  obtain ⟨f,hf,ha⟩ := he
  intro M hm c hc
  obtain ⟨i,g,hg,hb⟩ := hJ M hm c hc
  exact ⟨i,g∘f,hg.comp hf,fun x y h=>hb (f x) (f y) (ha x y h)⟩

#print axioms twice_edges
#print axioms maximum_iff_support
#print axioms maximum_exists
#print axioms mate_maximum
#print axioms ordinary_to_wild
#print axioms wild_mono_copy
end
end WildRamseyMaximumBridge
