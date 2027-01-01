/- The cycle-free branch of the exact original WOWII40 inequality. -/
import FCWOW40OrderedCycleCertificate

namespace FCWOW40CactusTree
open SimpleGraph Finset FCWOW40Ambient FCWOW40EvenHit FCWOW40OddBipartite FCWOW40PathFamily FCWOW40BridgeFiber
open scoped BigOperators
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}

theorem acyclic_with_edge_original_nat (hA : AcyclicLiteral G) {u v : V}
    (hadj : G.Adj u v) : pathCoverNumber G+bipSize G+1 ≤ 2*forestSize G := by
  let S : Fin 1 → Finset V := fun _ => hadj.toWalk.support.toFinset
  have hS : ∀ i, (S i).card=2 := by
    intro i
    simp [S,hadj.ne]
  obtain ⟨P,hP,hbound⟩ := complete_disjoint_paths G S
    (fun i j h => (h (Subsingleton.elim i j)).elim)
    (fun i => ⟨u,v,hadj.toWalk,Walk.IsPath.mk' (by simp [hadj.ne]),rfl⟩)
  have hsum : (∑ i : Fin 1, (S i).card)=2 := by simp [hS]
  rw [hsum,Fintype.card_fin] at hbound
  have hD : EvenCycleHit G ∅ := by
    intro w p hp _
    exact (hA p hp).elim
  have hB : BipartiteLiteral (G.induce ((univ : Finset V) : Set V)) := by
    apply bipartite_of_cycles_even
    intro w p hp
    let f : G.induce ((univ : Finset V) : Set V) ↪g G := SimpleGraph.Embedding.induce _
    exact (hA (p.map f.toHom) (hp.map f.injective)).elim
  exact cycle_deficiency_certificate G ∅ univ P 0 0 hD (by simp) hB (by simp) hP
    (by omega)

theorem acyclic_connected_nontrivial_original_nat [Nontrivial V]
    (hA : AcyclicLiteral G) (hG : G.Connected) :
    pathCoverNumber G+bipSize G+1 ≤ 2*forestSize G := by
  obtain ⟨u,v,hne⟩ := exists_pair_ne V
  obtain ⟨p,_⟩ := hG.exists_isPath u v
  obtain ⟨w,hadj,r,_⟩ := Walk.exists_eq_cons_of_ne hne p
  exact acyclic_with_edge_original_nat hA hadj

end FCWOW40CactusTree
