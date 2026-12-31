import FCSullivanGraphMiddleCut
namespace FCSullivanGraph
open FCSullivanLocal

theorem singleton_in_rank_control :
    cutRank (6 : Fin 7) 0=0 ∧ 0<cutRank (6 : Fin 7) 1 ∧
    0<cutRank (6 : Fin 7) 2 := by decide +kernel

theorem singleton_out_rank_control :
    cutRank (0 : Fin 7) 5≤5 ∧ cutRank (0 : Fin 7) 6≤5 ∧
    5<cutRank (0 : Fin 7) 0 := by decide +kernel

-- Actual 7-cycle plus mixed vertex7 with one incoming (0) and
-- two outgoing (1,2). Keep literal edges and delete the true cycle arc 6→0.
def oneMixed8 : Digraph (Fin 8) :=
  ⟨fun a b => (a.val<7 ∧ b.val<7 ∧ (a.val+1)%7=b.val) ∨
    (a.val=0 ∧ b.val=7) ∨ (a.val=7 ∧ (b.val=1 ∨ b.val=2))⟩
def fixtureCutRank (v : Fin 8) : Nat := if v.val=7 then 1 else 2*v.val

theorem fixture_cut_edge : oneMixed8.Adj 6 0 := by
  change (6<7 ∧ 0<7 ∧ (6+1)%7=0) ∨ (6=0 ∧ 0=7) ∨
    (6=7 ∧ (0=1 ∨ 0=2))
  decide +kernel

theorem fixture_cut_rank_mono : ∀ a b, oneMixed8.Adj a b →
    (a,b) ≠ ((6 : Fin 8),(0 : Fin 8)) → fixtureCutRank a < fixtureCutRank b := by
  change ∀ a b : Fin 8, ((a.val<7 ∧ b.val<7 ∧ (a.val+1)%7=b.val) ∨
    (a.val=0 ∧ b.val=7) ∨ (a.val=7 ∧ (b.val=1 ∨ b.val=2))) →
    (a,b) ≠ (6,0) → fixtureCutRank a < fixtureCutRank b
  decide +kernel

theorem fixture_cut_acyclic : ∀ v, ¬ Relation.TransGen
    (fun a b => oneMixed8.Adj a b ∧ (a,b)≠((6 : Fin 8),(0 : Fin 8))) v v := by
  intro v h
  have hh := strict_rank_path _ fixtureCutRank (fun a b h => fixture_cut_rank_mono a b h.1 h.2) h
  exact (lt_irrefl _) hh

theorem fixture_wrong_cut_not_increasing : ¬ fixtureCutRank 6 < fixtureCutRank 0 := by
  decide +kernel

#print axioms cut_rank_next
#print axioms cut_rank_at_cut
#print axioms cut_rank_before_cut
#print axioms forward_distance_pos
#print axioms mixed_cut_rank_threshold
#print axioms middle_rank_cycle
#print axioms middle_rank_outside
#print axioms middle_rank_cycle_edge
#print axioms level_one_cases
#print axioms shortest_no_loop
#print axioms middle_one_cut_rank
#print axioms strict_rank_path
#print axioms middle_one_cut_acyclic
#print axioms singleton_in_rank_control
#print axioms singleton_out_rank_control
#print axioms fixture_cut_edge
#print axioms fixture_cut_rank_mono
#print axioms fixture_cut_acyclic
#print axioms fixture_wrong_cut_not_increasing
end FCSullivanGraph
