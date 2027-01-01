import OPL181ExpandedChainOwner
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

namespace OPL181

/-- Every valid position in an actual chain is reachable from its core
    attachment, by native graph walks and one unit edge per induction. -/
theorem chain_coordinate_reachable (c : ChainIndex) :
    ∀ j : Nat, j≤chainLen c →
      expandedGraph.Reachable (Sum.inl (chainSpec c).first) (chainVertex c j) := by
  intro j
  induction j with
  | zero =>
    intro hj
    rw [chainVertex_start]
  | succ j ih =>
    intro h
    have he : expandedGraph.Adj (chainVertex c j) (chainVertex c (j+1)) :=
      ⟨c,j,by omega,Or.inl ⟨rfl,rfl⟩⟩
    exact (ih (by omega)).trans he.reachable

theorem chain_last_reachable (c : ChainIndex) (b : Vertex)
    (hb : (chainSpec c).last=some b) :
    expandedGraph.Reachable (Sum.inl (chainSpec c).first) (Sum.inl b) := by
  have h := chain_coordinate_reachable c (chainLen c) (Nat.le_refl _)
  rw [chainVertex_end c b hb] at h
  exact h

theorem connected_chain_endpoints (c : ChainIndex) (a b : Vertex)
    (h : ChainConnects c a b) :
    expandedGraph.Reachable (Sum.inl a) (Sum.inl b) := by
  rcases h with h|h
  · simpa [h.1] using chain_last_reachable c b h.2
  · have hr := chain_last_reachable c a h.2
    rw [h.1] at hr
    exact hr.symm

/-- A finite 17-row connected spanning witness in the actual core.
    The edge endpoints are all checked against the native chainSpec;
    no assertion about paths in the expanded 192 graph is enumerated. -/
theorem core_root_reachable (v : Vertex) :
    expandedGraph.Reachable (Sum.inl (0:Vertex)) (Sum.inl v) := by
  have h0 : expandedGraph.Reachable (Sum.inl (0:Vertex)) (Sum.inl (0:Vertex)) :=
    SimpleGraph.Reachable.rfl
  have h1 : expandedGraph.Reachable (Sum.inl (0:Vertex)) (Sum.inl (1:Vertex)) :=
    h0.trans (connected_chain_endpoints 0 0 1 (Or.inl ⟨by decide,by decide⟩))
  have h8 : expandedGraph.Reachable (Sum.inl (0:Vertex)) (Sum.inl (8:Vertex)) :=
    h0.trans (connected_chain_endpoints 1 0 8 (Or.inl ⟨by decide,by decide⟩))
  have h14 : expandedGraph.Reachable (Sum.inl (0:Vertex)) (Sum.inl (14:Vertex)) :=
    h0.trans (connected_chain_endpoints 2 0 14 (Or.inl ⟨by decide,by decide⟩))
  have h9 : expandedGraph.Reachable (Sum.inl (0:Vertex)) (Sum.inl (9:Vertex)) :=
    h1.trans (connected_chain_endpoints 3 1 9 (Or.inl ⟨by decide,by decide⟩))
  have h13 : expandedGraph.Reachable (Sum.inl (0:Vertex)) (Sum.inl (13:Vertex)) :=
    h1.trans (connected_chain_endpoints 4 1 13 (Or.inl ⟨by decide,by decide⟩))
  have h5 : expandedGraph.Reachable (Sum.inl (0:Vertex)) (Sum.inl (5:Vertex)) :=
    h8.trans (connected_chain_endpoints 14 8 5 (Or.inr ⟨by decide,by decide⟩))
  have h2 : expandedGraph.Reachable (Sum.inl (0:Vertex)) (Sum.inl (2:Vertex)) :=
    h14.trans (connected_chain_endpoints 7 14 2 (Or.inr ⟨by decide,by decide⟩))
  have h17 : expandedGraph.Reachable (Sum.inl (0:Vertex)) (Sum.inl (17:Vertex)) :=
    h14.trans (connected_chain_endpoints 23 14 17 (Or.inl ⟨by decide,by decide⟩))
  have h4 : expandedGraph.Reachable (Sum.inl (0:Vertex)) (Sum.inl (4:Vertex)) :=
    h13.trans (connected_chain_endpoints 12 13 4 (Or.inr ⟨by decide,by decide⟩))
  have h7 : expandedGraph.Reachable (Sum.inl (0:Vertex)) (Sum.inl (7:Vertex)) :=
    h5.trans (connected_chain_endpoints 13 5 7 (Or.inl ⟨by decide,by decide⟩))
  have h15 : expandedGraph.Reachable (Sum.inl (0:Vertex)) (Sum.inl (15:Vertex)) :=
    h5.trans (connected_chain_endpoints 15 5 15 (Or.inl ⟨by decide,by decide⟩))
  have h3 : expandedGraph.Reachable (Sum.inl (0:Vertex)) (Sum.inl (3:Vertex)) :=
    h2.trans (connected_chain_endpoints 5 2 3 (Or.inl ⟨by decide,by decide⟩))
  have h10 : expandedGraph.Reachable (Sum.inl (0:Vertex)) (Sum.inl (10:Vertex)) :=
    h2.trans (connected_chain_endpoints 6 2 10 (Or.inl ⟨by decide,by decide⟩))
  have h16 : expandedGraph.Reachable (Sum.inl (0:Vertex)) (Sum.inl (16:Vertex)) :=
    h17.trans (connected_chain_endpoints 25 17 16 (Or.inr ⟨by decide,by decide⟩))
  have h6 : expandedGraph.Reachable (Sum.inl (0:Vertex)) (Sum.inl (6:Vertex)) :=
    h7.trans (connected_chain_endpoints 16 7 6 (Or.inr ⟨by decide,by decide⟩))
  have h12 : expandedGraph.Reachable (Sum.inl (0:Vertex)) (Sum.inl (12:Vertex)) :=
    h3.trans (connected_chain_endpoints 8 3 12 (Or.inl ⟨by decide,by decide⟩))
  have h11 : expandedGraph.Reachable (Sum.inl (0:Vertex)) (Sum.inl (11:Vertex)) :=
    h6.trans (connected_chain_endpoints 17 6 11 (Or.inl ⟨by decide,by decide⟩))
  have hcase : ∀ v∈List.finRange 18, v=0 ∨ v=1 ∨ v=2 ∨ v=3 ∨ v=4 ∨ v=5 ∨ v=6 ∨ v=7 ∨ v=8 ∨ v=9 ∨ v=10 ∨ v=11 ∨ v=12 ∨ v=13 ∨ v=14 ∨ v=15 ∨ v=16 ∨ v=17 := by decide
  rcases hcase v (List.mem_finRange v) with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · subst v
    exact h0
  · subst v
    exact h1
  · subst v
    exact h2
  · subst v
    exact h3
  · subst v
    exact h4
  · subst v
    exact h5
  · subst v
    exact h6
  · subst v
    exact h7
  · subst v
    exact h8
  · subst v
    exact h9
  · subst v
    exact h10
  · subst v
    exact h11
  · subst v
    exact h12
  · subst v
    exact h13
  · subst v
    exact h14
  · subst v
    exact h15
  · subst v
    exact h16
  · subst v
    exact h17

theorem expanded_root_reachable (v : ExpandedVertex) :
    expandedGraph.Reachable (Sum.inl (0:Vertex)) v := by
  cases v with
  | inl a => exact core_root_reachable a
  | inr i =>
    obtain ⟨c,k,hk,he⟩ := interiorID_cover i
    have hcount := interior_count_le c
    have h := chain_coordinate_reachable c (k+1) (by omega)
    rw [chainVertex_interior c k hk,he] at h
    exact (core_root_reachable (chainSpec c).first).trans h

theorem expanded_connected : expandedGraph.Connected :=
  expandedGraph.connected_iff_exists_forall_reachable.mpr
    ⟨Sum.inl (0:Vertex),expanded_root_reachable⟩

end OPL181
