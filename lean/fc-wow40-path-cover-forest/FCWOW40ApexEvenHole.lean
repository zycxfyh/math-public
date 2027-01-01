/- At most one deleted vertex kills every induced even cycle.
   Heredity under native graph embeddings gives b≤f+1. -/
import FCWOW40DefectOne

namespace FCWOW40ApexEvenHole
open SimpleGraph Finset FCWOW40Ambient FCWOW40BridgeFiber FCWOW40EvenHole
open FCWOW40DefectOne FCWOW40CyclePaths

/-- Even-hole-freeness is inherited by an actual induced graph embedding.
    The adjacency reflection is essential; mere homomorphisms do not suffice. -/
theorem even_hole_free_of_embedding {V W : Type*}
    {G : SimpleGraph V} {H : SimpleGraph W} (e : H ↪g G)
    (hE : EvenHoleFreeLiteral G) : EvenHoleFreeLiteral H := by
  intro v p hp hpar
  let q := p.map e.toHom
  have hq : q.IsCycle := hp.map e.injective
  have hqp : q.length%2=0 := by simpa [q] using hpar
  obtain ⟨a,b,ha,hb,hab,hn⟩ := hE q hq hqp
  change a∈(p.map e.toHom).support at ha
  change b∈(p.map e.toHom).support at hb
  rw [Walk.support_map] at ha hb
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hb
  refine ⟨x,y,hx,hy,(e.map_adj_iff).mp hab,?_⟩
  intro he
  apply hn
  change s(e x,e y)∈(p.map e.toHom).edges
  rw [Walk.edges_map]
  exact List.mem_map.mpr ⟨s(x,y),he,rfl⟩

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}

/-- Literal one-vertex deletion to an even-hole-free graph. It does not
    require the deletion graph to contain no even simple cycles. -/
def ApexEvenHoleFreeLiteral (G : SimpleGraph V) : Prop :=
  ∃ x : V, EvenHoleFreeLiteral (G.induce ({x}ᶜ : Set V))

/-- Small graphs are trivially even-hole-free: no even simple cycle fits. -/
theorem even_hole_free_of_card_le_three (hcard : Fintype.card V≤3) :
    EvenHoleFreeLiteral G := by
  intro v p hp hpar
  have hmin := hp.three_le_length
  have hmax := p.support.toFinset.card_le_univ
  rw [cycle_support_card p hp] at hmax
  omega

theorem bip_le_forest_add_one_of_apex (hA : ApexEvenHoleFreeLiteral G) :
    bipSize G≤forestSize G+1 := by
  classical
  obtain ⟨x,hEx⟩ := hA
  obtain ⟨S,hB,hcard⟩ := maximum_bip_witness_exists G
  let T := S.erase x
  have hTS : T⊆S := Finset.erase_subset _ _
  have hDel : (T : Set V) ⊆ ({x}ᶜ : Set V) := by
    intro u hu
    change u≠x
    exact (mem_erase.mp hu).1
  let e : G.induce (T : Set V) ↪g G.induce ({x}ᶜ : Set V) :=
    G.induceHomOfLE hDel
  have hET : EvenHoleFreeLiteral (G.induce (T : Set V)) :=
    even_hole_free_of_embedding e hEx
  have hBT := bipartite_induced_subset hTS hB
  have hF := bipartite_even_hole_free_acyclic hBT hET
  have hf := forest_card_lower G hF
  have hc : S.card≤T.card+1 := by
    by_cases hx : x∈S
    · exact (Finset.card_erase_add_one hx).ge
    · have he : T=S := Finset.erase_eq_of_notMem hx
      rw [he]
      omega
  omega

theorem apex_even_hole_free_original_nat [Nontrivial V]
    (hG : G.Connected) (hA : ApexEvenHoleFreeLiteral G) :
    pathCoverNumber G+bipSize G+1≤2*forestSize G :=
  defect_one_original_nat hG (bip_le_forest_add_one_of_apex hA)

theorem apex_even_hole_free_original_ceiling [Nontrivial V]
    (hG : G.Connected) (hA : ApexEvenHoleFreeLiteral G) :
    ⌈(((pathCoverNumber G : ℝ)+(bipSize G : ℝ)+1)/2)⌉≤(forestSize G : ℤ) :=
  literal_ceil_of_nat _ _ _ (apex_even_hole_free_original_nat hG hA)

end FCWOW40ApexEvenHole
