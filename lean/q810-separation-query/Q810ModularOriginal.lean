import Q810ModularClosure

namespace Q810.ModularChallenge
open SimpleGraph
universe u v
variable {V : Type u} [LinearOrder V] [Fintype V]
variable {I : Type v} [DecidableEq I] [Fintype I]

theorem originalGoal (f : V → I) (Q : SimpleGraph I) : OriginalGoal f Q := by
  intro G hsur hG hchildren hqual
  have hGood := goodGoal f Q G hsur hG hchildren hqual
  obtain ⟨k,hsize,_⟩ := hqual
  obtain ⟨a,b,_,_,hab,_⟩ := enhancedCapGoal f Q G k hG
    (child_cap_of_nontrivial f G k hchildren hsize)
  obtain ⟨x,y,hxy,hne,hmin⟩ := Q810.closest_of_D G
    hGood.1 a b hab
  exact ⟨x,y,hxy,hne,Q810.toggle_adj G x y hxy,Q810.toggle_other G x y,hmin⟩

theorem singleChange_eq_toggle (G K : SimpleGraph V) (x y : V) (hne : x ≠ y)
    (hflip : K.Adj x y ↔ ¬ G.Adj x y)
    (hother : ∀ a b : V, ¬ ((a=x ∧ b=y) ∨ (a=y ∧ b=x)) → (K.Adj a b ↔ G.Adj a b)) :
    K = Q810.edgeToggle G x y := by
  classical
  have hpair : K.Adj x y ↔ (Q810.edgeToggle G x y).Adj x y :=
    hflip.trans (Q810.toggle_adj G x y hne).symm
  ext a b
  by_cases h : (a=x ∧ b=y) ∨ (a=y ∧ b=x)
  · rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact hpair
    · exact ⟨fun h => (hpair.mp h.symm).symm,fun h => (hpair.mpr h.symm).symm⟩
  · exact (hother a b h).trans (Q810.toggle_other G x y a b h).symm

theorem originalBridgeGoal (V : Type u) [LinearOrder V] [Fintype V] : OriginalBridgeGoal V := by
  intro G
  constructor
  · rintro ⟨x,y,hxy,hne,hle⟩
    exact ⟨Q810.edgeToggle G x y,hne,
      ⟨x,y,hxy,Q810.toggle_adj G x y hxy,Q810.toggle_other G x y⟩,hle⟩
  · rintro ⟨K,hne,⟨x,y,hxy,hflip,hother⟩,hle⟩
    have he := singleChange_eq_toggle G K x y hxy hflip hother
    refine ⟨x,y,hxy,?_,?_⟩
    · rw [← he]
      exact hne
    · rw [← he]
      exact hle

theorem modular_source_nearest (f : V → I) (Q : SimpleGraph I)
    (G : SimpleGraph V) (hsur : Function.Surjective f) (hG : SameQuotient f Q G)
    (hchildren : childrenGood f G) (hqual : ∃ k : I, qualifyingBlock f Q k) :
    SourceNearest G := by
  obtain ⟨x,y,hxy,hne,hflip,hother,hle⟩ := originalGoal f Q G hsur hG hchildren hqual
  exact ⟨Q810.edgeToggle G x y,hne,⟨x,y,hxy,hflip,hother⟩,hle⟩

end Q810.ModularChallenge
