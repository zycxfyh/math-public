import P062FeedbackAnalysis
import Mathlib.Combinatorics.SimpleGraph.Star

/-! Original P062 literal infinite K_{s,2,1} family, s>=2.
No finite enumeration; actual maximum-matching-immunity premise. -/
namespace WildRamseyIndependentFeedbackSpec
open Classical
open WildRamseyTwoLayer
noncomputable section

def part (s : ℕ) (x : Fin (s+3)) : Fin 3 :=
  if x.val < s then 0 else if x.val < s+2 then 1 else 2

def tripartite (s : ℕ) : SimpleGraph (Fin (s+3)) where
  Adj x y := part s x ≠ part s y
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h rfl⟩

def firstPart (s : ℕ) : Finset (Fin (s+3)) :=
  Finset.univ.filter (fun x => x.val < s)

def tripartite_structure_goal : Prop :=
  ∀ s : ℕ, 2 ≤ s →
    (firstPart s).card = s ∧ (firstPart s).Nonempty ∧
    independentOn (tripartite s) (firstPart s) ∧
    ((tripartite s).induce {y : Fin (s+3) | y ∉ firstPart s}).IsAcyclic ∧
    Fintype.card {y : Fin (s+3) // y ∉ firstPart s} = 3 ∧
    Nonbipartite (tripartite s) ∧ MatchingImmune (tripartite s)

def root (s : ℕ) : Fin (s+3) := ⟨s+2,by omega⟩
def second0 (s : ℕ) : Fin (s+3) := ⟨s,by omega⟩
def second1 (s : ℕ) : Fin (s+3) := ⟨s+1,by omega⟩

theorem mem_firstPart (s : ℕ) (x : Fin (s+3)) :
    x ∈ firstPart s ↔ x.val < s := by simp [firstPart]

theorem part_root (s : ℕ) : part s (root s) = 2 := by
  simp [part,root,show ¬s+2<s by omega]

theorem part_second0 (s : ℕ) : part s (second0 s) = 1 := by
  simp [part,second0]

theorem part_second1 (s : ℕ) : part s (second1 s) = 1 := by
  simp [part,second1,show ¬s+1<s by omega]

theorem part_first {s : ℕ} {x : Fin (s+3)} (hx : x.val < s) : part s x = 0 := by
  simp [part,hx]

theorem part_middle {s : ℕ} {x : Fin (s+3)}
    (hx : s ≤ x.val) (hx' : x.val < s+2) : part s x = 1 := by
  simp [part,show ¬x.val<s by omega,hx']

theorem part_of_nonroot {s : ℕ} {x : Fin (s+3)} (hx : x ≠ root s) :
    x.val < s+2 := by
  have hne : x.val ≠ s+2 := fun h => hx (Fin.ext h)
  have hlt := x.isLt
  omega

theorem tripartite_first_card (s : ℕ) : (firstPart s).card = s := by
  classical
  let e : Fin s ≃ {x : Fin (s+3) // x ∈ firstPart s} := {
    toFun := fun x => ⟨⟨x.val,by have := x.isLt; omega⟩,(mem_firstPart s _).mpr x.isLt⟩
    invFun := fun x => ⟨x.val.val,(mem_firstPart s x.val).mp x.property⟩
    left_inv := fun x => Fin.ext rfl
    right_inv := fun x => Subtype.ext (Fin.ext rfl) }
  simpa only [Fintype.card_fin,Fintype.card_coe] using (Fintype.card_congr e).symm

theorem tripartite_complement_card (s : ℕ) :
    Fintype.card {x : Fin (s+3) // x ∉ firstPart s} = 3 := by
  classical
  let e : Fin 3 ≃ {x : Fin (s+3) // x ∉ firstPart s} := {
    toFun := fun x => ⟨⟨s+x.val,by have := x.isLt; omega⟩,
      fun h => (Nat.not_lt_of_ge (Nat.le_add_right s x.val)) ((mem_firstPart s _).mp h)⟩
    invFun := fun x => ⟨x.val.val-s,by
      have hl := x.val.isLt
      have hge : s ≤ x.val.val := Nat.le_of_not_gt (fun h => x.property ((mem_firstPart s _).mpr h))
      omega⟩
    left_inv := fun x => Fin.ext (by simp)
    right_inv := fun x => Subtype.ext (Fin.ext (by
      have hge : s ≤ x.val.val := Nat.le_of_not_gt (fun h => x.property ((mem_firstPart s _).mpr h))
      change s+(x.val.val-s) = x.val.val
      omega)) }
  simpa only [Fintype.card_fin] using (Fintype.card_congr e).symm

theorem tripartite_complement_acyclic (s : ℕ) :
    ((tripartite s).induce {y : Fin (s+3) | y ∉ firstPart s}).IsAcyclic := by
  classical
  let r : {y : Fin (s+3) // y ∉ firstPart s} :=
    ⟨root s,fun h => (show ¬(root s).val < s by change ¬s+2<s; omega)
      ((mem_firstPart s _).mp h)⟩
  have hsub : (tripartite s).induce {y : Fin (s+3) | y ∉ firstPart s} ≤
      SimpleGraph.starGraph r := by
    intro x y hadj
    apply SimpleGraph.starGraph_adj.mpr
    refine ⟨fun he => by subst y; exact (tripartite s).irrefl hadj,?_⟩
    by_contra hnone
    have hx : x ≠ r := fun h => hnone (Or.inl h)
    have hy : y ≠ r := fun h => hnone (Or.inr h)
    have hx' : x.val ≠ root s := fun h => hx (Subtype.ext h)
    have hy' : y.val ≠ root s := fun h => hy (Subtype.ext h)
    have hxge : s ≤ x.val.val := Nat.le_of_not_gt (fun h => x.property ((mem_firstPart s _).mpr h))
    have hyge : s ≤ y.val.val := Nat.le_of_not_gt (fun h => y.property ((mem_firstPart s _).mpr h))
    have hxpart := part_middle hxge (part_of_nonroot hx')
    have hypart := part_middle hyge (part_of_nonroot hy')
    exact hadj (hxpart.trans hypart.symm)
  exact SimpleGraph.IsAcyclic.anti hsub (SimpleGraph.isAcyclic_starGraph r)

theorem tripartite_root_adj (s : ℕ) (x : Fin (s+3)) (hx : x ≠ root s) :
    (tripartite s).Adj (root s) x := by
  change part s (root s) ≠ part s x
  rw [part_root]
  by_cases h : x.val < s
  · rw [part_first h]
    decide
  · rw [part_middle (Nat.le_of_not_gt h) (part_of_nonroot hx)]
    decide

theorem tripartite_other_neighbour (s : ℕ) (hs : 2 ≤ s) (x : Fin (s+3))
    (hx : x ≠ root s) :
    ∃ y : Fin (s+3), y ≠ root s ∧ (tripartite s).Adj x y := by
  by_cases h : x.val < s
  · refine ⟨second0 s,?_ ,?_⟩
    · intro he
      have hh := congrArg Fin.val he
      change s = s+2 at hh
      omega
    · change part s x ≠ part s (second0 s)
      rw [part_first h,part_second0]
      decide
  · let z : Fin (s+3) := ⟨0,by omega⟩
    refine ⟨z,?_,?_⟩
    · intro he
      have hh := congrArg Fin.val he
      change 0 = s+2 at hh
      omega
    · change part s x ≠ part s z
      rw [part_middle (Nat.le_of_not_gt h) (part_of_nonroot hx),
        part_first (show z.val < s by change 0<s; omega)]
      decide

theorem matching_adj_unique {X : Type*} {G : SimpleGraph X} {M : G.Subgraph}
    (hM : M.IsMatching) {x y z : X} (hy : M.Adj x y) (hz : M.Adj x z) : y = z := by
  exact hM.eq_of_adj_left hy hz

theorem universal_with_other_neighbour_immune {X : Type*} (G : SimpleGraph X) (r : X)
    (hr : ∀ x, x ≠ r → G.Adj r x)
    (hother : ∀ x, x ≠ r → ∃ y, y ≠ r ∧ G.Adj x y) : MatchingImmune G := by
  classical
  intro M hM
  let J := G.deleteEdges M.edgeSet
  apply (SimpleGraph.connected_iff_exists_forall_reachable J).mpr
  refine ⟨r,?_⟩
  intro x
  by_cases hx : x = r
  · subst x
    exact SimpleGraph.Reachable.refl _
  · by_cases hm : M.Adj r x
    · obtain ⟨y,hy,hxy⟩ := hother x hx
      have hne : y ≠ x := (G.ne_of_adj hxy).symm
      have hnry : ¬ M.Adj r y := fun h => hne (matching_adj_unique hM h hm)
      have hnxy : ¬ M.Adj x y := fun h => hy (matching_adj_unique hM h hm.symm)
      have hry : J.Adj r y :=
        SimpleGraph.deleteEdges_adj.mpr ⟨hr y hy,fun h => hnry (SimpleGraph.Subgraph.mem_edgeSet.mp h)⟩
      have hyx : J.Adj y x :=
        (SimpleGraph.deleteEdges_adj.mpr
          ⟨hxy,fun h => hnxy (SimpleGraph.Subgraph.mem_edgeSet.mp h)⟩ : J.Adj x y).symm
      exact hry.reachable.trans hyx.reachable
    · have hrx : J.Adj r x :=
        SimpleGraph.deleteEdges_adj.mpr ⟨hr x hx,fun h => hm (SimpleGraph.Subgraph.mem_edgeSet.mp h)⟩
      exact hrx.reachable

theorem tripartite_immune (s : ℕ) (hs : 2 ≤ s) : MatchingImmune (tripartite s) :=
  universal_with_other_neighbour_immune (tripartite s) (root s)
    (tripartite_root_adj s) (tripartite_other_neighbour s hs)

theorem tripartite_nonbipartite (s : ℕ) (hs : 2 ≤ s) : Nonbipartite (tripartite s) := by
  intro p
  let a : Fin (s+3) := ⟨0,by omega⟩
  let b := second0 s
  let c := root s
  have ha : part s a = 0 := part_first (show a.val < s by change 0<s; omega)
  have hb : part s b = 1 := part_second0 s
  have hc : part s c = 2 := part_root s
  have hab : (tripartite s).Adj a b := by
    change part s a ≠ part s b
    rw [ha,hb]; decide
  have hac : (tripartite s).Adj a c := by
    change part s a ≠ part s c
    rw [ha,hc]; decide
  have hbc : (tripartite s).Adj b c := by
    change part s b ≠ part s c
    rw [hb,hc]; decide
  by_cases hab' : p a = p b
  · exact ⟨a,b,hab,hab'⟩
  · by_cases hac' : p a = p c
    · exact ⟨a,c,hac,hac'⟩
    · have hbc' : p b = p c := by
        cases h0 : p a <;> cases h1 : p b <;> cases h2 : p c <;> simp_all
      exact ⟨b,c,hbc,hbc'⟩

theorem tripartite_structure : tripartite_structure_goal := by
  intro s hs
  have hcard := tripartite_first_card s
  refine ⟨hcard,Finset.card_pos.mp ?_,?_,tripartite_complement_acyclic s,
    tripartite_complement_card s,tripartite_nonbipartite s hs,tripartite_immune s hs⟩
  · rw [hcard]
    omega
  · intro x hx y hy h
    change part s x ≠ part s y at h
    rw [part_first ((mem_firstPart s x).mp hx),
      part_first ((mem_firstPart s y).mp hy)] at h
    exact h rfl

#print axioms mem_firstPart
#print axioms part_root
#print axioms part_second0
#print axioms part_second1
#print axioms part_first
#print axioms part_middle
#print axioms part_of_nonroot
#print axioms tripartite_first_card
#print axioms tripartite_complement_card
#print axioms tripartite_complement_acyclic
#print axioms tripartite_root_adj
#print axioms tripartite_other_neighbour
#print axioms matching_adj_unique
#print axioms universal_with_other_neighbour_immune
#print axioms tripartite_immune
#print axioms tripartite_nonbipartite
#print axioms tripartite_structure
end
end WildRamseyIndependentFeedbackSpec
