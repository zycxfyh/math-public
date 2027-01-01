/- Exact original WOWII Graph Conjecture 40 for conventional finite
   connected nontrivial cactus graphs. The graph is a native SimpleGraph.
   No supplied decomposition/ordered family/transversal remains. -/
import FCWOW40CactusRepresentative
import FCWOW40CactusTree
import Mathlib.Data.Fintype.Prod

namespace FCWOW40CactusComplete
open SimpleGraph FCWOW40BridgeFiber FCWOW40Ambient FCWOW40LiteralSpanning
open FCWOW40CactusFundamental FCWOW40CactusRepresentative
open FCWOW40FiniteDepthOrder FCWOW40OrderedCycleCertificate FCWOW40CactusTree
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}

/-- Finite enumeration of actual unordered off-tree edges. No graph or
    cycle enumeration, and no new Sym2 finite instance exported. -/
theorem outside_edge_enumeration {T : SimpleGraph V}
    (hne : ∃ e : Sym2 V, e∈G.edgeSet ∧ e∉T.edgeSet) :
    ∃ k : Nat, ∃ e : Fin (k+1) → Sym2 V,
      Function.Injective e ∧
      (∀ i, e i∈G.edgeSet ∧ e i∉T.edgeSet) ∧
      (∀ f : Sym2 V, f∈G.edgeSet → f∉T.edgeSet → ∃ i, e i=f) := by
  classical
  letI : Finite (Sym2 V) :=
    Finite.of_surjective (fun p : V×V => s(p.1,p.2)) (by
      intro e
      refine e.inductionOn ?_
      intro a b
      exact ⟨(a,b),rfl⟩)
  let E := {e : Sym2 V // e∈G.edgeSet ∧ e∉T.edgeSet}
  letI : Fintype E := Fintype.ofFinite E
  obtain ⟨f,hfG,hfT⟩ := hne
  have hpos : 0<Fintype.card E :=
    Fintype.card_pos_iff.mpr ⟨⟨f,hfG,hfT⟩⟩
  let k := Fintype.card E-1
  have hcard : Fintype.card E=k+1 := by
    dsimp [k]
    omega
  let en : Fin (k+1) ≃ E := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨k,fun i => (en i).val,?_,fun i => (en i).property,?_⟩
  · intro i j he
    exact en.injective (Subtype.ext he)
  · intro f hfG hfT
    obtain ⟨i,hi⟩ := en.surjective ⟨f,hfG,hfT⟩
    exact ⟨i,congrArg Subtype.val hi⟩

/-- On a cactus, choose a spanning tree, then one actual fundamental
    cycle per off-tree edge. Sort its nearest root anchor by depth.
    Distinct ordered cycles overlap only at the later anchor and every
    actual cycle has an equal-length representative. -/
theorem ordered_family_from_cactus (hc : CactusLiteral G)
    {T : SimpleGraph V} (hle : T≤G) (hTC : T.Connected)
    (hTA : AcyclicLiteral T)
    (hne : ∃ e : Sym2 V, e∈G.edgeSet ∧ e∉T.edgeSet) :
    ∃ k : Nat, ∃ a : Fin (k+1) → V, ∃ q : ∀ i, G.Walk (a i) (a i),
      (∀ i, (q i).IsCycle) ∧
      (∀ i j, i<j → ∀ z∈(q i).support, z∈(q j).support → z=a j) ∧
      (∀ {v : V} (p : G.Walk v v), p.IsCycle →
        ∃ i, p.length=(q i).length ∧ a i∈p.support) := by
  classical
  obtain ⟨k,e,he,hem,hesur⟩ := outside_edge_enumeration hne
  obtain ⟨r⟩ := hTC.nonempty
  let P : ∀ z : V, T.Walk r z := fun z =>
    Classical.choose (hTC.exists_isPath r z)
  have hP : ∀ z, (P z).IsPath := fun z =>
    Classical.choose_spec (hTC.exists_isPath r z)
  let C : ∀ i, RootedCycle (G:=G) P (e i) := fun i =>
    Classical.choice (exists_rooted_cycle P hP hle hTC hTA
      (e i) (hem i).1 (hem i).2)
  obtain ⟨f,hf,horder⟩ := finite_depth_order (fun i => (P (C i).anchor).length)
  let a : Fin (k+1) → V := fun i => (C (f i)).anchor
  let q : ∀ i, G.Walk (a i) (a i) := fun i => (C (f i)).rotated
  refine ⟨k,a,q,fun i => (C (f i)).rotated_cycle,?_,?_⟩
  · intro i j hij z hzi hzj
    have hn : e (f i)≠e (f j) := fun hh =>
      (ne_of_lt hij) (hf.1 (he hh))
    exact RootedCycle.ordered_overlap hc (C (f i)) (C (f j))
      hn (hem (f i)).2 (horder i j hij) hzi hzj
  · intro v p hp
    obtain ⟨g,hg,hgT⟩ := cycle_has_nonTree_edge hTA p hp
    obtain ⟨i,hi⟩ := hesur g (p.edges_subset_edgeSet hg) hgT
    obtain ⟨j,hj⟩ := hf.2 i
    have hg' : e (f j)∈p.edges := by rw [hj,hi]; exact hg
    exact ⟨j,RootedCycle.covers_actual_cycle hc (C (f j)) p hp hg'⟩

/-- Literal Nat form of the original conjecture on a conventional
    cactus. The cycle-free branch includes all nontrivial finite trees. -/
theorem cactus_original_nat [Nontrivial V]
    (hG : G.Connected) (hc : CactusLiteral G) :
    pathCoverNumber G+bipSize G+1 ≤ 2*forestSize G := by
  classical
  obtain ⟨T,hle,hTC,hTA⟩ := exists_literal_spanning_tree hG
  by_cases hne : ∃ e : Sym2 V, e∈G.edgeSet ∧ e∉T.edgeSet
  · obtain ⟨k,a,q,hq,horder,hcover⟩ :=
      ordered_family_from_cactus hc hle hTC hTA hne
    apply ordered_cycle_original_nat a q hq horder
    intro v p hp
    obtain ⟨i,hl,ha⟩ := hcover p hp
    exact ⟨i,congrArg (fun n : Nat => n % 2) hl,ha⟩
  · have hGT : G≤T := by
      intro u v huv
      by_contra hn
      exact hne ⟨s(u,v),huv,hn⟩
    have he : G=T := le_antisymm hGT hle
    rw [he]
    exact acyclic_connected_nontrivial_original_nat hTA hTC

end FCWOW40CactusComplete
