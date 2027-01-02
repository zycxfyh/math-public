import ConnectedSixChain
import Mathlib.Combinatorics.SimpleGraph.LineGraph
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

namespace ConnectedSix
universe u
variable {V : Type u} (G : SimpleGraph V)

/-- A native connected edge partition, expressed by pairwise disjoint six-edge
fibres of the edge set and connectivity in the induced line graph. -/
def HasConnectedSixPartition : Prop :=
  ∃ P : Type u, ∃ f : P × Fin 6 ≃ G.edgeSet,
    ∀ p : P, (G.lineGraph.induce (Set.range (fun i : Fin 6 => f (p,i)))).Connected

theorem chain_to_partition (h : HasSixEdgeChainPartition G) :
    HasConnectedSixPartition G := by
  obtain ⟨P,f,hf⟩ := h
  refine ⟨P,f,?_⟩
  intro p
  let S : Set G.edgeSet := Set.range (fun i : Fin 6 => f (p,i))
  let H := G.lineGraph.induce S
  let v (i : Fin 6) : S := ⟨f (p,i),⟨i,rfl⟩⟩
  have ha (k : Fin 5) : H.Adj (v k.castSucc) (v k.succ) := by
    apply SimpleGraph.lineGraph_adj_iff_exists.mpr
    refine ⟨?_,hf p k⟩
    intro he
    have hh : (p,k.castSucc)=(p,k.succ) := f.injective he
    have := congrArg Prod.snd hh
    simp [Fin.ext_iff] at this
  have hr (i : Fin 6) : H.Reachable (v 0) (v i) := by
    fin_cases i
    · exact SimpleGraph.Reachable.refl _
    · exact (ha 0).reachable
    · exact (ha 0).reachable.trans (ha 1).reachable
    · exact ((ha 0).reachable.trans (ha 1).reachable).trans (ha 2).reachable
    · exact (((ha 0).reachable.trans (ha 1).reachable).trans (ha 2).reachable).trans (ha 3).reachable
    · exact ((((ha 0).reachable.trans (ha 1).reachable).trans (ha 2).reachable).trans (ha 3).reachable).trans (ha 4).reachable
  change H.Connected
  refine { preconnected := ?_, nonempty := ⟨v 0⟩ }
  intro x y
  obtain ⟨i,hi⟩ := x.property
  obtain ⟨j,hj⟩ := y.property
  have hx : x = v i := Subtype.ext hi.symm
  have hy : y = v j := Subtype.ext hj.symm
  rw [hx,hy]
  exact (hr i).symm.trans (hr j)


variable {A B E : Type u} (L : A × Fin 3 ≃ E) (R : B × Fin 3 ≃ E)

theorem aligned_inflated_connected_partition (h : Aligned L R) :
  HasConnectedSixPartition (inflated L R) :=
  chain_to_partition _ (aligned_inflated_partition L R h)

-- #print axioms chain_to_partition
-- #print axioms aligned_inflated_connected_partition
end ConnectedSix
