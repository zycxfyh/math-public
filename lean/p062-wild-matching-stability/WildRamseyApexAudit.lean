import WildRamseyApexForest
import WildRamseyDensityAudit
import Mathlib.Tactic.FinCases

namespace WildRamseyApexAudit
open Classical Filter Topology WildRamseyTwoLayer WildRamseyOriginalDensity
open WildRamseyApexForest
noncomputable section

/-- The converse partition bridge: nontrivial matching cuts are exactly
    obstructions to matching deletion connectivity. -/
theorem no_cut_native {V : Type*} [Nonempty V] (H : SimpleGraph V)
    (hcut : NoMatchingCut H) : MatchingImmune H := by
  intro M hm
  refine SimpleGraph.Connected.mk ?_
  intro x y
  let G := H.deleteEdges M.edgeSet
  let p (z : V) : Bool := decide (G.Reachable x z)
  have cross (v w : V) (ha : H.Adj v w) (hp : p v≠p w) : M.Adj v w := by
    by_contra hm'
    have hG : G.Adj v w := SimpleGraph.deleteEdges_adj.mpr
      ⟨ha,fun h=>hm' (SimpleGraph.Subgraph.mem_edgeSet.mp h)⟩
    have he : G.Reachable x v ↔ G.Reachable x w :=
      ⟨fun h=>h.trans hG.reachable,fun h=>h.trans hG.symm.reachable⟩
    exact hp (by simp [p,he])
  have hc : MatchingCross H p := by
    intro v w z hvw hvz hpw hpz
    exact hm.eq_of_adj_left (cross v w hvw hpw) (cross v z hvz hpz)
  have h := hcut p hc x y
  have hx : p x=true := by
    simp [p,SimpleGraph.Reachable.refl]
  have hy : p y=true := h.symm.trans hx
  exact of_decide_eq_true hy

def F1 : SimpleGraph (Fin 6) := SimpleGraph.edge 2 1
def F2 : SimpleGraph (Fin 6) := F1 ⊔ SimpleGraph.edge 3 1
def F3 : SimpleGraph (Fin 6) := F2 ⊔ SimpleGraph.edge 4 1
def F4 : SimpleGraph (Fin 6) := F3 ⊔ SimpleGraph.edge 5 2

/-- Six-point example with no universal vertex:
    edges 12,13,14,25 and 02,03,04,05.
    Deleting 0 leaves a tree (and an unused isolated vertex before induce). -/
def six : SimpleGraph (Fin 6) :=
  F4 ⊔ SimpleGraph.edge 0 2 ⊔ SimpleGraph.edge 0 3 ⊔
    SimpleGraph.edge 0 4 ⊔ SimpleGraph.edge 0 5

theorem isolated_unreachable {V : Type*} (G : SimpleGraph V) {u v : V}
    (hne : u≠v) (hiso : ∀w,¬G.Adj u w) : ¬G.Reachable u v := by
  intro h
  obtain ⟨w,hw⟩ := (SimpleGraph.mem_support G).mp (G.mem_support_of_reachable hne h)
  exact hiso w hw

theorem F4_acyclic : F4.IsAcyclic := by
  have h1 : F1.IsAcyclic := by
    have h := (SimpleGraph.isAcyclic_bot (V:=Fin 6)).sup_edge_of_not_reachable
      (isolated_unreachable (⊥ : SimpleGraph (Fin 6)) (u:=2) (v:=1) (by decide) (by simp))
    simpa [F1] using h
  have h2 : F2.IsAcyclic := h1.sup_edge_of_not_reachable
    (isolated_unreachable F1 (u:=3) (v:=1) (by decide)
      (by intro w; simp [F1,SimpleGraph.edge_adj]))
  have h3 : F3.IsAcyclic := h2.sup_edge_of_not_reachable
    (isolated_unreachable F2 (u:=4) (v:=1) (by decide)
      (by intro w; simp [F2,F1,SimpleGraph.edge_adj]))
  exact h3.sup_edge_of_not_reachable
    (isolated_unreachable F3 (u:=5) (v:=2) (by decide)
      (by intro w; simp [F3,F2,F1,SimpleGraph.edge_adj]))

theorem six_apex_forest : (six.induce {y | y≠(0 : Fin 6)}).IsAcyclic := by
  have he : six.induce {y | y≠(0 : Fin 6)}=F4.induce {y | y≠(0 : Fin 6)} := by
    ext x y
    have hx : x.val≠0 := x.property
    have hy : y.val≠0 := y.property
    simp [six,SimpleGraph.induce_adj,SimpleGraph.edge_adj,hx,hy]
  rw [he]
  exact F4_acyclic.induce _

theorem six_nonbipartite : Nonbipartite six := by
  intro p
  by_cases h02 : p 0=p 2
  · exact ⟨0,2,by simp [six,F4,F3,F2,F1,SimpleGraph.edge_adj],h02⟩
  · by_cases h05 : p 0=p 5
    · exact ⟨0,5,by simp [six,F4,F3,F2,F1,SimpleGraph.edge_adj],h05⟩
    · have h25 : p 2=p 5 := by
        cases h0:p 0 <;> cases h2:p 2 <;> cases h5:p 5 <;> simp_all
      exact ⟨2,5,by simp [six,F4,F3,F2,F1,SimpleGraph.edge_adj],h25⟩

theorem six_no_matching_cut : NoMatchingCut six := by
  intro p hp
  have h02 : six.Adj 0 2 := by simp [six,F4,F3,F2,F1,SimpleGraph.edge_adj]
  have h05 : six.Adj 0 5 := by simp [six,F4,F3,F2,F1,SimpleGraph.edge_adj]
  have h25 : six.Adj 2 5 := by simp [six,F4,F3,F2,F1,SimpleGraph.edge_adj]
  have h12 : six.Adj 1 2 := by simp [six,F4,F3,F2,F1,SimpleGraph.edge_adj]
  have h13 : six.Adj 1 3 := by simp [six,F4,F3,F2,F1,SimpleGraph.edge_adj]
  have h14 : six.Adj 1 4 := by simp [six,F4,F3,F2,F1,SimpleGraph.edge_adj]
  have h03 : six.Adj 0 3 := by simp [six,F4,F3,F2,F1,SimpleGraph.edge_adj]
  have h04 : six.Adj 0 4 := by simp [six,F4,F3,F2,F1,SimpleGraph.edge_adj]
  have p02 : p 0=p 2 := by
    by_contra h
    by_cases e : p 0=p 5
    · exact (by decide : (0:Fin 6)≠5)
          (hp 2 0 5 h02.symm h25 (Ne.symm h) (fun hh=>h (e.trans hh.symm)))
    · exact (by decide : (2:Fin 6)≠5) (hp 0 2 5 h02 h05 h e)
  have p05 : p 0=p 5 := by
    by_contra h
    exact (by decide : (0:Fin 6)≠2)
      (hp 5 0 2 h05.symm h25.symm (Ne.symm h) (fun hh=>h (p02.trans hh.symm)))
  have p01 : p 0=p 1 := by
    by_contra h
    have p12 : p 1≠p 2 := fun e=>h (p02.trans e.symm)
    have p13 : p 1=p 3 := by
      by_contra e
      exact (by decide : (2:Fin 6)≠3) (hp 1 2 3 h12 h13 p12 e)
    have p14 : p 1=p 4 := by
      by_contra e
      exact (by decide : (2:Fin 6)≠4) (hp 1 2 4 h12 h14 p12 e)
    exact (by decide : (3:Fin 6)≠4)
      (hp 0 3 4 h03 h04 (fun e=>h (e.trans p13.symm)) (fun e=>h (e.trans p14.symm)))
  have p03 : p 0=p 3 := by
    by_contra h
    exact (by decide : (0:Fin 6)≠1)
      (hp 3 0 1 h03.symm h13.symm (Ne.symm h) (fun e=>h (p01.trans e.symm)))
  have p04 : p 0=p 4 := by
    by_contra h
    exact (by decide : (0:Fin 6)≠1)
      (hp 4 0 1 h04.symm h14.symm (Ne.symm h) (fun e=>h (p01.trans e.symm)))
  have hall (x : Fin 6) : p 0=p x := by
    fin_cases x
    · rfl
    · exact p01
    · exact p02
    · exact p03
    · exact p04
    · exact p05
  intro x y
  exact (hall x).symm.trans (hall y)

theorem six_matching_immune : MatchingImmune six := no_cut_native six six_no_matching_cut

theorem six_no_universal : ∀v : Fin 6,∃ w : Fin 6,w≠v ∧ ¬six.Adj v w := by
  intro v
  fin_cases v
  · exact ⟨1,by decide,by simp [six,F4,F3,F2,F1,SimpleGraph.edge_adj]⟩
  · exact ⟨0,by decide,by simp [six,F4,F3,F2,F1,SimpleGraph.edge_adj]⟩
  · exact ⟨3,by decide,by simp [six,F4,F3,F2,F1,SimpleGraph.edge_adj]⟩
  · exact ⟨2,by decide,by simp [six,F4,F3,F2,F1,SimpleGraph.edge_adj]⟩
  · exact ⟨2,by decide,by simp [six,F4,F3,F2,F1,SimpleGraph.edge_adj]⟩
  · exact ⟨1,by decide,by simp [six,F4,F3,F2,F1,SimpleGraph.edge_adj]⟩

/-- Concrete pointwise conclusion beyond K3 and beyond universal apex. -/
theorem six_pointwise :
    Tendsto (fun n=>Real.log (W six (n+1):ℝ)/Real.log (R six (n+1):ℝ)) atTop (𝓝 1) :=
  apex_forest_pointwise six 0 six_apex_forest (by simp)
    six_nonbipartite six_matching_immune

#check WildRamseyApexForest.apex_ramsey_step
#check WildRamseyApexForest.apex_ordinary_recurrence
#check WildRamseyApexForest.apex_forest_pointwise
#check WildRamseyApexForest.apex_forest_defect_bound
#check six_pointwise
#print axioms ForestPeel.leafOrder_of_acyclic
#print axioms ForestPeel.triangle_peel_negative
#print axioms WildRamseyForestIndependent.forest_embed
#print axioms WildRamseyForestIndependent.forest_free_independent
#print axioms WildRamseyApexNeighbour.apex_extend
#print axioms WildRamseyApexNeighbour.independent_drop_colour
#print axioms WildRamseyRecurrenceLimit.exponential_R
#print axioms WildRamseyRecurrenceLimit.recurrence_defect_bound
#print axioms WildRamseyApexForest.apex_ordinary_recurrence
#print axioms WildRamseyApexForest.apex_forest_pointwise
#print axioms WildRamseyApexForest.apex_forest_defect_bound
#print axioms no_cut_native
#print axioms six_apex_forest
#print axioms six_nonbipartite
#print axioms six_matching_immune
#print axioms six_no_universal
#print axioms six_pointwise
end
end WildRamseyApexAudit
