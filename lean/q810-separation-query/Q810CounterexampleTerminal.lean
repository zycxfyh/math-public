import Q810CounterexamplePrivateAll
import Q810CounterexampleCoreDistance
import Q810CoverFin
import Q810RefutedSourceStatement

namespace Q810.Counterexample
open SimpleGraph

/-- The exact original conjecture is false: one actual finite labelled
unweighted graph has a distinct competitor closer than EVERY one-edge
toggle. All finite cover, cavity and metric results are proved dependencies,
not assumptions of this theorem. -/
theorem strict_counterexample : StrictCounterexampleGoal := by
  obtain ⟨m,⟨Y⟩⟩:=CoverFin.cover_exists
  have hsize:2≤labelCount m:=by
    simp [labelCount,Carrier]
  have hc:=core_distance m Y
  refine ⟨labelCount m,hsize,graphG Y,graphH Y,hc.1,?_⟩
  intro x y hne
  have hp:2*rootMean Y<
      normDistance (graphG Y) (Q810.edgeToggle (graphG Y) x y):=by
    by_cases h:x∈core Y ∧ y∈core Y
    · exact hc.2.2 x y h.1 h.2 hne
    · exact private_all m Y x y hne h
  have hnorm:normDistance (graphG Y) (graphH Y)<
      normDistance (graphG Y) (Q810.edgeToggle (graphG Y) x y):=by
    rw [hc.2.1]
    exact hp
  unfold normDistance at hnorm
  have hden:0<(2:ℚ)^(Fintype.card (Label m)-2):=pow_pos (by decide) _
  have hh: (Q810.distance (graphG Y) (graphH Y):ℚ)<
      (Q810.distance (graphG Y) (Q810.edgeToggle (graphG Y) x y):ℚ):=
    (div_lt_div_iff_of_pos_right hden).mp hnorm
  exact_mod_cast hh

/-- Actual original source-facing nearest-single-edge API is refuted.
The strict comparison against all individual toggles suffices for every
candidate single-change neighbor via the prior verified exact bridge. -/
theorem original_conjecture_one_false : RefutedSourceGoal := by
  obtain ⟨n,hn,G,H,hne,hlt⟩:=strict_counterexample
  refine ⟨n,hn,G,?_⟩
  intro hs
  obtain ⟨K,hK,⟨x,y,hxy,hflip,hother⟩,hle⟩:=hs
  have he:=Q810.ModularChallenge.singleChange_eq_toggle G K x y hxy hflip hother
  have hh:=hle H hne.symm
  rw [he] at hh
  exact (not_le_of_gt (hlt x y hxy)) hh

#print axioms strict_counterexample
#print axioms original_conjecture_one_false
end Q810.Counterexample
