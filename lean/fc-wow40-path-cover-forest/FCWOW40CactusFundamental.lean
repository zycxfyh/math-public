/- Conventional cactus cycle-edge-set condition and the spanning-tree
   fundamental-cycle bridge. No cycle enumeration or incidence graph. -/
import FCWOW40OrderedCycleCertificate

namespace FCWOW40CactusFundamental
open SimpleGraph Finset FCWOW40BridgeFiber
variable {V : Type*} {G T : SimpleGraph V}

/-- Distinct undirected simple-cycle edge sets have at most one common
    vertex. Rotations and reversals of the same cycle are not distinct. -/
def CactusLiteral (G : SimpleGraph V) : Prop :=
  ∀ {a b : V} (p : G.Walk a a) (q : G.Walk b b), p.IsCycle → q.IsCycle →
    ∀ {x y : V}, x ≠ y → x ∈ p.support → y ∈ p.support →
      x ∈ q.support → y ∈ q.support → p.edgeSet = q.edgeSet

theorem same_cycle_edge_length_support {a b : V}
    (p : G.Walk a a) (q : G.Walk b b) (hp : p.IsCycle) (hq : q.IsCycle)
    (he : p.edgeSet = q.edgeSet) :
    p.length=q.length ∧ ∀ z, z∈p.support ↔ z∈q.support := by
  classical
  have hm : ∀ e : Sym2 V, e∈p.edges ↔ e∈q.edges := by
    intro e
    change e∈p.edgeSet ↔ e∈q.edgeSet
    rw [he]
  have hf : p.edges.toFinset=q.edges.toFinset := by
    ext e
    simpa only [List.mem_toFinset] using hm e
  have hn : p.edges.toFinset.card=q.edges.toFinset.card := congrArg Finset.card hf
  rw [List.toFinset_card_of_nodup hp.isCircuit.isTrail.edges_nodup,Walk.length_edges,
    List.toFinset_card_of_nodup hq.isCircuit.isTrail.edges_nodup,Walk.length_edges] at hn
  refine ⟨hn,?_⟩
  intro z
  rw [Walk.mem_support_iff_exists_mem_edges_of_not_nil hp.not_nil,
    Walk.mem_support_iff_exists_mem_edges_of_not_nil hq.not_nil]
  constructor
  · rintro ⟨e,hep,hze⟩
    exact ⟨e,(hm e).mp hep,hze⟩
  · rintro ⟨e,heq,hze⟩
    exact ⟨e,(hm e).mpr heq,hze⟩

theorem cactus_cycles_shared_edge (hc : CactusLiteral G) {a b : V}
    (p : G.Walk a a) (q : G.Walk b b) (hp : p.IsCycle) (hq : q.IsCycle)
    {e : Sym2 V} (hep : e∈p.edges) (heq : e∈q.edges) :
    p.edgeSet=q.edgeSet := by
  revert hep heq
  refine e.inductionOn ?_
  intro u v hep heq
  exact hc p q hp hq (p.adj_of_mem_edges hep).ne
    (p.fst_mem_support_of_mem_edges hep) (p.snd_mem_support_of_mem_edges hep)
    (q.fst_mem_support_of_mem_edges heq) (q.snd_mem_support_of_mem_edges heq)

def fundamentalWalk (hle : T ≤ G) {u v : V} (hg : G.Adj u v)
    (p : T.Walk v u) : G.Walk u u :=
  Walk.cons hg (p.mapLe hle)

theorem fundamental_walk_data (hle : T ≤ G) {u v : V} (hg : G.Adj u v)
    (hnt : ¬ T.Adj u v) (p : T.Walk v u) (hp : p.IsPath) :
    (fundamentalWalk hle hg p).IsCycle ∧ s(u,v) ∈ (fundamentalWalk hle hg p).edges ∧
    (∀ e∈(fundamentalWalk hle hg p).edges, e∉T.edgeSet → e=s(u,v)) ∧
    (∀ z, z∈(fundamentalWalk hle hg p).support ↔ z∈p.support) := by
  let q := fundamentalWalk hle hg p
  have hc : q.IsCycle := by
    change (Walk.cons hg (p.mapLe hle)).IsCycle
    apply (Walk.cons_isCycle_iff _ _).mpr
    refine ⟨hp.mapLe hle,?_⟩
    rw [Walk.edges_mapLe_eq_edges]
    intro he
    exact hnt (p.edges_subset_edgeSet he)
  have he : q.edges=s(u,v)::p.edges := by
    change (Walk.cons hg (p.mapLe hle)).edges = _
    rw [Walk.edges_cons,Walk.edges_mapLe_eq_edges]
  have hs : q.support=u::p.support := by
    change (Walk.cons hg (p.mapLe hle)).support = _
    rw [Walk.support_cons,Walk.support_mapLe_eq_support]
  refine ⟨hc,by rw [he]; simp,?_,?_⟩
  · intro e heq heT
    rw [he] at heq
    rcases List.mem_cons.mp heq with h|h
    · exact h
    · exact (heT (p.edges_subset_edgeSet h)).elim
  · intro z
    rw [hs,List.mem_cons]
    constructor
    · rintro (rfl|h)
      · exact p.end_mem_support
      · exact h
    · exact Or.inr

/-- A cycle of an ambient graph cannot lie entirely in a spanning forest. -/
theorem cycle_has_nonTree_edge (hT : AcyclicLiteral T) {a : V}
    (p : G.Walk a a) (hp : p.IsCycle) :
    ∃ e∈p.edges, e∉T.edgeSet := by
  classical
  by_contra hn
  have hall : ∀ e∈p.edges, e∈T.edgeSet := by
    intro e he
    by_contra h
    exact hn ⟨e,he,h⟩
  exact hT (p.transfer T hall) (hp.transfer hall)

/-- Every edge outside a spanning tree indexes its fundamental cycle. -/
theorem nonTree_edge_cycle (hle : T ≤ G) (hT : T.Connected)
    (e : Sym2 V) (heG : e∈G.edgeSet) (heT : e∉T.edgeSet) :
    ∃ (u v : V) (p : T.Walk v u) (q : G.Walk u u), e=s(u,v) ∧ p.IsPath ∧
      q.IsCycle ∧ e∈q.edges ∧ (∀ f∈q.edges, f∉T.edgeSet → f=e) ∧
      (∀ z, z∈q.support ↔ z∈p.support) := by
  revert heG heT
  refine e.inductionOn ?_
  intro u v heG heT
  have hg : G.Adj u v := heG
  have hn : ¬ T.Adj u v := heT
  obtain ⟨p,hp⟩ := hT.exists_isPath v u
  let q := fundamentalWalk hle hg p
  obtain ⟨hqc,he,hu,hs⟩ := fundamental_walk_data hle hg hn p hp
  exact ⟨u,v,p,q,rfl,hp,hqc,he,hu,hs⟩

/-- On a conventional cactus, every simple cycle contains exactly one
    non-tree edge of every spanning tree. No extra decomposition premise. -/
theorem cactus_cycle_unique_nonTree (hc : CactusLiteral G) (hle : T ≤ G)
    (hT : T.Connected ∧ AcyclicLiteral T) {a : V} (p : G.Walk a a) (hp : p.IsCycle) :
    ∃! e : Sym2 V, e∈p.edges ∧ e∉T.edgeSet := by
  obtain ⟨e,hep,heT⟩ := cycle_has_nonTree_edge hT.2 p hp
  obtain ⟨u,v,r,q,heq,hr,hq,heqmem,hunique,hs⟩ :=
    nonTree_edge_cycle hle hT.1 e (p.edges_subset_edgeSet hep) heT
  have heq' := cactus_cycles_shared_edge hc p q hp hq hep heqmem
  refine ⟨e,⟨hep,heT⟩,?_⟩
  intro f hf
  have hfq : f∈q.edges := by
    change f∈q.edgeSet
    rw [← heq']
    exact hf.1
  exact hunique f hfq hf.2

end FCWOW40CactusFundamental
