import OPL181ExpandedNativeTerminal
import PendantEdgeCount
import PendantConnected

namespace OPL181

open PendantExtension

/-- The three tips of the certified expanded graph, in K,M,R order. -/
def tipVertex (i : Fin 3) : ExpandedVertex :=
  match i.val with
  | 0 => liftIV 115
  | 1 => liftIV 147
  | _ => liftIV 173

theorem tipVertex_injective : Function.Injective tipVertex := by
  have h : ∀ i∈List.finRange 3, ∀ j∈List.finRange 3,
      tipVertex i=tipVertex j → i=j := by decide
  intro i j he
  exact h i (List.mem_finRange i) j (List.mem_finRange j) he

def tipEmbedding : Fin 3 ↪ ExpandedVertex := ⟨tipVertex,tipVertex_injective⟩

abbrev PendantVertex (t : Nat) := ExtVertex ExpandedVertex (Fin 3) t

def pendantGraph (t : Nat) : SimpleGraph (PendantVertex t) :=
  nativeGraph expandedGraph tipEmbedding t

noncomputable def pendantEdgeFintype (t : Nat) : Fintype ↥(pendantGraph t).edgeSet := by
  letI := expandedEdgeFintype
  exact nativeEdgeFintype expandedGraph tipEmbedding t

theorem pendant_vertex_card (t : Nat) :
    Fintype.card (PendantVertex t)=192+3*t := by
  have h := vertex_card (V:=ExpandedVertex) (A:=Fin 3) t
  rw [expanded_card,Fintype.card_fin] at h
  exact h

theorem pendant_edge_card (t : Nat) :
    @Fintype.card ↥(pendantGraph t).edgeSet (pendantEdgeFintype t)=200+3*t := by
  letI := expandedEdgeFintype
  have h := edge_card expandedGraph tipEmbedding t
  change @Fintype.card ↥(pendantGraph t).edgeSet (pendantEdgeFintype t)=
    @Fintype.card ↥expandedGraph.edgeSet expandedEdgeFintype+Fintype.card (Fin 3)*t at h
  rw [expanded_edge_card,Fintype.card_fin] at h
  exact h

theorem pendant_connected (t : Nat) : (pendantGraph t).Connected :=
  native_connected expandedGraph tipEmbedding t expanded_connected

end OPL181
