import OPL181ExpandedCoordinates
import Mathlib.Combinatorics.SimpleGraph.Basic

namespace OPL181

/-- An actual unordered unit edge of one supplied chain, named by its
    left zero-based coordinate. No other pairs are declared adjacent. -/
def UnitEdge (c : ChainIndex) (j : Nat) (u v : ExpandedVertex) : Prop :=
  j<chainLen c ∧
    ((u=chainVertex c j ∧ v=chainVertex c (j+1)) ∨
      (u=chainVertex c (j+1) ∧ v=chainVertex c j))

def expandedAdj (u v : ExpandedVertex) : Prop :=
  ∃ c : ChainIndex, ∃ j : Nat, UnitEdge c j u v

def coreUnitAdj (u v : ExpandedVertex) : Prop :=
  ∃ c : ChainIndex, ∃ j : Nat, c.val<26 ∧ UnitEdge c j u v

def armUnitAdj (u v : ExpandedVertex) : Prop :=
  ∃ c : ChainIndex, ∃ j : Nat, 26≤c.val ∧ UnitEdge c j u v

theorem unit_edge_symm {c : ChainIndex} {j : Nat} {u v : ExpandedVertex}
    (h : UnitEdge c j u v) : UnitEdge c j v u := by
  rcases h with ⟨hj,h|h⟩
  · exact ⟨hj,Or.inr ⟨h.2,h.1⟩⟩
  · exact ⟨hj,Or.inl ⟨h.2,h.1⟩⟩

theorem unit_edge_ne {c : ChainIndex} {j : Nat} {u v : ExpandedVertex}
    (h : UnitEdge c j u v) : u≠v := by
  intro he
  subst v
  rcases h with ⟨hj,h|h⟩
  · have hp := chainVertex_injective c j (j+1) (by omega) (by omega)
      (h.1.symm.trans h.2)
    omega
  · have hp := chainVertex_injective c j (j+1) (by omega) (by omega)
      (h.2.symm.trans h.1)
    omega

theorem expanded_adj_symm : Symmetric expandedAdj := by
  intro u v h
  obtain ⟨c,j,he⟩ := h
  exact ⟨c,j,unit_edge_symm he⟩

theorem expanded_adj_irrefl : ∀ u : ExpandedVertex, ¬expandedAdj u u := by
  intro u h
  obtain ⟨c,j,he⟩ := h
  exact unit_edge_ne he rfl

/-- Literal 192-vertex subdivision graph: no arbitrary edge table on 192
    labels, only consecutive positions from the existing weighted rows. -/
def expandedGraph : SimpleGraph ExpandedVertex where
  Adj := expandedAdj
  symm := ⟨fun _ _ h => expanded_adj_symm h⟩
  loopless := ⟨fun u h => expanded_adj_irrefl u h⟩

theorem expanded_adj_cases (u v : ExpandedVertex) :
    expandedAdj u v ↔ coreUnitAdj u v ∨ armUnitAdj u v := by
  constructor
  · rintro ⟨c,j,h⟩
    by_cases hc : c.val<26
    · exact Or.inl ⟨c,j,hc,h⟩
    · exact Or.inr ⟨c,j,by omega,h⟩
  · rintro (⟨c,j,_,h⟩|⟨c,j,_,h⟩)
    · exact ⟨c,j,h⟩
    · exact ⟨c,j,h⟩

/-- Complete adjacency neighborhood of an interior tag, at coordinate k+1.
    Every incident edge is in its unique chain. There is a predecessor and
    a successor exactly when the coordinate is not the last arm position. -/
theorem interior_adj_iff (c : ChainIndex) (k : Nat) (hk : k<interiorCount c)
    (v : ExpandedVertex) :
    expandedAdj (Sum.inr (interiorID c k hk)) v ↔
      v=chainVertex c k ∨
        (k+1<chainLen c ∧ v=chainVertex c (k+2)) := by
  constructor
  · rintro ⟨d,j,hj,he⟩
    rcases he with ⟨hu,hv⟩|⟨hu,hv⟩
    · obtain ⟨hd,hj'⟩ := chainVertex_interior_unique d c j k hk hu.symm
      subst d
      subst j
      exact Or.inr ⟨hj,hv⟩
    · obtain ⟨hd,hj'⟩ := chainVertex_interior_unique d c (j+1) k hk hu.symm
      subst d
      have h : j=k := by omega
      subst j
      exact Or.inl hv
  · rintro (rfl|⟨hnext,rfl⟩)
    · have hlen := interior_count_le c
      exact ⟨c,k,by omega,Or.inr ⟨(chainVertex_interior c k hk).symm,rfl⟩⟩
    · exact ⟨c,k+1,hnext,Or.inl ⟨(chainVertex_interior c k hk).symm,rfl⟩⟩

theorem interior_two_neighbors (c : ChainIndex) (k : Nat)
    (hk : k<interiorCount c) (h : k+1<chainLen c) :
    ∃ a b : ExpandedVertex, a≠b ∧
      ∀ v : ExpandedVertex, expandedAdj (Sum.inr (interiorID c k hk)) v ↔
        v=a ∨ v=b := by
  refine ⟨chainVertex c k,chainVertex c (k+2),?_,?_⟩
  · intro he
    have hh := chainVertex_injective c k (k+2) (by omega) (by omega) he
    omega
  · intro v
    rw [interior_adj_iff c k hk v]
    simp [h]

theorem interior_tip_one_neighbor (c : ChainIndex) (k : Nat)
    (hk : k<interiorCount c) (h : k+1=chainLen c) :
    26≤c.val ∧ ∃ a : ExpandedVertex, ∀ v : ExpandedVertex,
      expandedAdj (Sum.inr (interiorID c k hk)) v ↔ v=a := by
  have hc : 26≤c.val := by
    by_contra hn
    have h' := chain_core_interior c (by omega)
    omega
  refine ⟨hc,chainVertex c k,?_⟩
  intro v
  rw [interior_adj_iff c k hk v]
  have hn : ¬k+1<chainLen c := by omega
  simp [hn]

/-- All actual neighbors of a core vertex are the first or last unit
    steps of incident chains, including the first step of an attached arm. -/
theorem core_adj_iff (u : Vertex) (v : ExpandedVertex) :
    expandedAdj (Sum.inl u) v ↔
      (∃ c : ChainIndex, (chainSpec c).first=u ∧ v=chainVertex c 1) ∨
      (∃ c : ChainIndex, (chainSpec c).last=some u ∧ v=chainVertex c (chainLen c-1)) := by
  constructor
  · rintro ⟨c,j,hj,he⟩
    rcases he with ⟨hu,hv⟩|⟨hu,hv⟩
    · rcases chainVertex_core_cases c j u (by omega) hu.symm with ⟨h0,hf⟩|⟨hl,hf⟩
      · subst j
        exact Or.inl ⟨c,hf,hv⟩
      · omega
    · rcases chainVertex_core_cases c (j+1) u (by omega) hu.symm with ⟨h0,hf⟩|⟨hl,hf⟩
      · omega
      · have hj' : j=chainLen c-1 := by omega
        exact Or.inr ⟨c,hf,by simpa [hj'] using hv⟩
  · rintro (⟨c,hu,hv⟩|⟨c,hu,hv⟩)
    · exact ⟨c,0,chain_len_pos c,Or.inl ⟨by simp [hu],hv⟩⟩
    · have hp := chain_len_pos c
      have hs : chainLen c-1+1=chainLen c := by omega
      refine ⟨c,chainLen c-1,by omega,Or.inr ⟨?_,hv⟩⟩
      rw [hs,chainVertex_end c u hu]

theorem interior_two_neighborSet (c : ChainIndex) (k : Nat)
    (hk : k<interiorCount c) (h : k+1<chainLen c) :
    expandedGraph.neighborSet (Sum.inr (interiorID c k hk)) =
      ({chainVertex c k,chainVertex c (k+2)} : Set ExpandedVertex) := by
  ext v
  change expandedAdj (Sum.inr (interiorID c k hk)) v ↔
    v∈({chainVertex c k,chainVertex c (k+2)} : Set ExpandedVertex)
  rw [interior_adj_iff c k hk v]
  simp [h]

theorem interior_tip_neighborSet (c : ChainIndex) (k : Nat)
    (hk : k<interiorCount c) (h : k+1=chainLen c) :
    expandedGraph.neighborSet (Sum.inr (interiorID c k hk)) =
      ({chainVertex c k} : Set ExpandedVertex) := by
  ext v
  change expandedAdj (Sum.inr (interiorID c k hk)) v ↔
    v∈({chainVertex c k} : Set ExpandedVertex)
  rw [interior_adj_iff c k hk v]
  have hn : ¬k+1<chainLen c := by omega
  simp [hn]

end OPL181
