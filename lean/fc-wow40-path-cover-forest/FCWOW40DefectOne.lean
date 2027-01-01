/- Exact original WOWII40 for b≤f+1, using the connected strengthened
   endpoint theorem. The p≤1 case uses only actual small induced sets. -/
import FCWOW40ConnectedEndpoints
import FCWOW40EvenHole

namespace FCWOW40DefectOne
open SimpleGraph Finset FCWOW40Ambient FCWOW40BridgeFiber FCWOW40LocalShore
open FCWOW40CyclePaths FCWOW40EvenHole FCWOW40EndpointForest FCWOW40ConnectedEndpoints
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}

/-- Literal bipartite condition restricts to any smaller induced set. -/
theorem bipartite_induced_subset {S T : Finset V} (hTS : T⊆S)
    (hB : BipartiteLiteral (G.induce (S : Set V))) :
    BipartiteLiteral (G.induce (T : Set V)) := by
  obtain ⟨c,hc⟩ := (bipartite_literal_iff _).mp hB
  let f : ↥(T : Set V) → ↥(S : Set V) := fun z => ⟨z.val,hTS z.property⟩
  refine (bipartite_literal_iff _).mpr ⟨fun z => c (f z),?_⟩
  intro a b h
  exact hc (f a) (f b) h

variable [Fintype V]

/-- A bipartite graph on at most three actual vertices is acyclic. -/
theorem bipartite_card_le_three_acyclic (hB : BipartiteLiteral G)
    (hcard : Fintype.card V≤3) : AcyclicLiteral G := by
  intro v p hp
  have hmin := hp.three_le_length
  have he := bipartite_closed_even hB p
  have hmax := p.support.toFinset.card_le_univ
  rw [cycle_support_card p hp] at hmax
  omega

theorem three_le_forest_of_three_le_bip (h : 3≤bipSize G) : 3≤forestSize G := by
  classical
  obtain ⟨S,hB,hcard⟩ := maximum_bip_witness_exists G
  obtain ⟨T,hTS,hTcard⟩ := Finset.exists_subset_card_eq (show 3≤S.card by omega)
  have hBT := bipartite_induced_subset hTS hB
  have hsize : Fintype.card ↥(T : Set V) = 3 :=
    (Fintype.card_of_finset' (p := (T : Set V)) T (fun _ => Iff.rfl)).trans hTcard
  have hF := bipartite_card_le_three_acyclic hBT (by omega)
  have hf := forest_card_lower G hF
  omega

theorem two_le_forest_of_edge {u v : V} (hadj : G.Adj u v) :
    2≤forestSize G := by
  let S : Finset V := {v}
  have hS : IndependentOn G S := by
    intro a ha b hb h
    exact h.ne ((mem_singleton.mp ha).trans (mem_singleton.mp hb).symm)
  have hf := forest_card_lower G (independent_insert_forest hS u)
  have hc : (insert u S).card=2 := by simp [S,hadj.ne]
  omega

/-- Numerical defect at most one suffices; no graph class premise beyond
    connected nontrivial and this exact induced-order condition. -/
theorem defect_one_original_nat [Nontrivial V] (hG : G.Connected)
    (hDefect : bipSize G≤forestSize G+1) :
    pathCoverNumber G+bipSize G+1≤2*forestSize G := by
  obtain ⟨u,v,hne⟩ := exists_pair_ne V
  obtain ⟨p,_⟩ := hG.exists_isPath u v
  obtain ⟨w,hadj,r,_⟩ := Walk.exists_eq_cons_of_ne hne p
  have h1 := pathCover_succ_le_forest_of_edge hadj
  by_cases h2 : 2≤pathCoverNumber G
  · have hstrong := connected_pathCover_add_two_le_forest hG h2
    omega
  · by_cases hbf : bipSize G≤forestSize G
    · omega
    · have hf2 := two_le_forest_of_edge hadj
      have hb3 : 3≤bipSize G := by omega
      have hf3 := three_le_forest_of_three_le_bip hb3
      omega

theorem defect_one_original_ceiling [Nontrivial V] (hG : G.Connected)
    (hDefect : bipSize G≤forestSize G+1) :
    ⌈(((pathCoverNumber G : ℝ)+(bipSize G : ℝ)+1)/2)⌉≤(forestSize G : ℤ) :=
  literal_ceil_of_nat _ _ _ (defect_one_original_nat hG hDefect)

end FCWOW40DefectOne
