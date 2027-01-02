import P062FeedbackTripartite
import ForestPeel

/-! Literal original infinite-family consumers and actual structural guards. -/
namespace WildRamseyIndependentFeedbackSpec
open Classical Filter Topology
open ForestPeel WildRamseyOriginalDensity
noncomputable section

def tripartite_no_apex_goal : Prop :=
  ∀ s : ℕ, 2 ≤ s → ∀ a : Fin (s+3),
    ¬ ((tripartite s).induce {y : Fin (s+3) | y ≠ a}).IsAcyclic

def tripartite_pointwise_goal : Prop :=
  ∀ s : ℕ, 2 ≤ s →
    Tendsto (fun n => Real.log (W (tripartite s) (n+1) : ℝ) /
      Real.log (R (tripartite s) (n+1) : ℝ)) atTop (𝓝 1)

def complete_four_guard_goal : Prop :=
  ¬ ∃ S : Finset (Fin 4), independentOn (SimpleGraph.completeGraph (Fin 4)) S ∧
    ((SimpleGraph.completeGraph (Fin 4)).induce
      {y : Fin 4 | y ∉ S}).IsAcyclic

theorem tripartite_three_neighbours (s : ℕ) (hs : 2 ≤ s) (x : Fin (s+3)) :
    ∃ y z w : Fin (s+3), y ≠ z ∧ y ≠ w ∧ z ≠ w ∧
      (tripartite s).Adj x y ∧ (tripartite s).Adj x z ∧ (tripartite s).Adj x w := by
  let a : Fin (s+3) := ⟨0,by omega⟩
  let b : Fin (s+3) := ⟨1,by omega⟩
  have ha : part s a = 0 := part_first (show a.val < s by change 0<s;omega)
  have hb : part s b = 0 := part_first (show b.val < s by change 1<s;omega)
  have hab : a ≠ b := by
    intro h
    have h' := congrArg Fin.val h
    change 0=1 at h'
    omega
  have hsr : second0 s ≠ root s := by
    intro h
    have h' := congrArg Fin.val h
    change s=s+2 at h'
    omega
  have hss : second0 s ≠ second1 s := by
    intro h
    have h' := congrArg Fin.val h
    change s=s+1 at h'
    omega
  have hs1r : second1 s ≠ root s := by
    intro h
    have h' := congrArg Fin.val h
    change s+1=s+2 at h'
    omega
  have har : a ≠ root s := by
    intro h
    have h' := congrArg Fin.val h
    change 0=s+2 at h'
    omega
  have hbr : b ≠ root s := by
    intro h
    have h' := congrArg Fin.val h
    change 1=s+2 at h'
    omega
  have has : a ≠ second0 s := by
    intro h
    have h' := congrArg Fin.val h
    change 0=s at h'
    omega
  have hbs : b ≠ second0 s := by
    intro h
    have h' := congrArg Fin.val h
    change 1=s at h'
    omega
  by_cases hx : x.val < s
  · refine ⟨second0 s,second1 s,root s,hss,hsr,hs1r,?_,?_,?_⟩
    · change part s x ≠ part s (second0 s)
      rw [part_first hx,part_second0]; decide
    · change part s x ≠ part s (second1 s)
      rw [part_first hx,part_second1]; decide
    · change part s x ≠ part s (root s)
      rw [part_first hx,part_root]; decide
  · by_cases hx' : x.val < s+2
    · have hp := part_middle (Nat.le_of_not_gt hx) hx'
      refine ⟨a,b,root s,hab,har,hbr,?_,?_,?_⟩
      · change part s x ≠ part s a
        rw [hp,ha]; decide
      · change part s x ≠ part s b
        rw [hp,hb]; decide
      · change part s x ≠ part s (root s)
        rw [hp,part_root]; decide
    · have hxv : x.val = s+2 := by have h := x.isLt; omega
      have hxr : x = root s := Fin.ext hxv
      subst x
      refine ⟨a,b,second0 s,hab,has,hbs,?_,?_,?_⟩
      · change part s (root s) ≠ part s a
        rw [part_root,ha]; decide
      · change part s (root s) ≠ part s b
        rw [part_root,hb]; decide
      · change part s (root s) ≠ part s (second0 s)
        rw [part_root,part_second0]; decide

theorem tripartite_no_apex : tripartite_no_apex_goal := by
  classical
  intro s hs a hforest
  let F := (tripartite s).induce {y : Fin (s+3) | y ≠ a}
  have hExists : ∃ x : Fin (s+3), x ≠ a := by
    by_cases h : (0 : Fin (s+3)) = a
    · refine ⟨1,?_⟩
      intro hh
      have h' := congrArg Fin.val (hh.trans h.symm)
      change 1=0 at h'
      omega
    · exact ⟨0,h⟩
  obtain ⟨v,hv⟩ := hExists
  letI : Nonempty {y : Fin (s+3) // y ≠ a} := ⟨⟨v,hv⟩⟩
  obtain ⟨x,hx⟩ := ForestPeel.exists_peel_vertex F hforest
  obtain ⟨y,z,w,hyz,hyw,hzw,hxy,hxz,hxw⟩ :=
    tripartite_three_neighbours s hs x.val
  have hcon (u v : Fin (s+3)) (hu : u ≠ a) (hv : v ≠ a)
      (hxu : (tripartite s).Adj x.val u) (hxv : (tripartite s).Adj x.val v)
      (hne : u ≠ v) : False :=
    hne (congrArg Subtype.val (hx ⟨u,hu⟩ ⟨v,hv⟩ hxu hxv))
  by_cases hya : y = a
  · exact hcon z w (fun h => hyz (hya.trans h.symm))
      (fun h => hyw (hya.trans h.symm)) hxz hxw hzw
  · by_cases hza : z = a
    · exact hcon y w hya (fun h => hzw (hza.trans h.symm)) hxy hxw hyw
    · exact hcon y z hya hza hxy hxz hyz

theorem tripartite_pointwise : tripartite_pointwise_goal := by
  intro s hs
  obtain ⟨hcard,hne,hind,hacy,hf,hn,hi⟩ := tripartite_structure s hs
  have hf' : 2 ≤ Fintype.card {y : Fin (s+3) // y ∉ firstPart s} := by
    rw [hf]; decide
  exact original_pointwise (tripartite s) (firstPart s) hne hind hacy hf' hn hi

theorem complete_four_guard : complete_four_guard_goal := by
  classical
  rintro ⟨S,hind,hacy⟩
  have hcard : S.card ≤ 1 := Finset.card_le_one.mpr (by
    intro x hx y hy
    by_contra h
    exact hind x hx y hy ((SimpleGraph.top_adj _ _).mpr h))
  let C : Finset (Fin 4) := Finset.univ \ S
  have hC : C.card = 4-S.card := by
    dsimp [C]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S)]
    simp
  have hC3 : 3 ≤ C.card := by omega
  obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0 < C.card by omega)
  letI : Nonempty {y : Fin 4 // y ∉ S} :=
    ⟨⟨v,(Finset.mem_sdiff.mp hv).2⟩⟩
  obtain ⟨a,ha⟩ := ForestPeel.exists_peel_vertex
    ((SimpleGraph.completeGraph (Fin 4)).induce {y : Fin 4 | y ∉ S}) hacy
  have haC : a.val ∈ C := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,a.property⟩
  have hE : 1 < (C.erase a.val).card := by
    rw [Finset.card_erase_of_mem haC]
    omega
  obtain ⟨y,hy,z,hz,hyz⟩ := Finset.one_lt_card.mp hE
  have hyS : y ∉ S := (Finset.mem_sdiff.mp (Finset.mem_erase.mp hy).2).2
  have hzS : z ∉ S := (Finset.mem_sdiff.mp (Finset.mem_erase.mp hz).2).2
  have hay : a.val ≠ y := (Finset.mem_erase.mp hy).1.symm
  have haz : a.val ≠ z := (Finset.mem_erase.mp hz).1.symm
  exact hyz (congrArg Subtype.val
    (ha ⟨y,hyS⟩ ⟨z,hzS⟩ ((SimpleGraph.top_adj _ _).mpr hay) ((SimpleGraph.top_adj _ _).mpr haz)))

theorem singleton_common_zero :
    (common (⊥ : SimpleGraph (Fin 1)) Finset.univ ({0} : Finset (Fin 1))).card = 0 := by
  classical
  simp [common]

#print axioms tripartite_three_neighbours
#print axioms tripartite_no_apex
#print axioms tripartite_pointwise
#print axioms complete_four_guard
#print axioms singleton_common_zero
end
end WildRamseyIndependentFeedbackSpec
