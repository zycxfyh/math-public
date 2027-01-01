/- An even-hole-free graph has no chordless even simple cycle. Every
   induced bipartite subgraph is therefore a forest. This obtains the
   original inequality for this standard class, including chordal graphs. -/
import FCWOW40EndpointForest
import FCWOW40OddBipartite
import FCWOW40AmbientCeiling

namespace FCWOW40EvenHole
open SimpleGraph Finset FCWOW40BridgeFiber FCWOW40Ambient FCWOW40LocalShore
open FCWOW40OddBipartite FCWOW40EndpointForest
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}

/-- Literal actual-walk formulation: every even simple cycle in G
    possesses an edge joining two supported vertices outside its own
    undirected edge list. This is the standard even-hole-free condition. -/
def EvenHoleFreeLiteral (G : SimpleGraph V) : Prop :=
  ∀ {v : V} (p : G.Walk v v), p.IsCycle → p.length%2=0 →
    ∃ a b : V, a∈p.support ∧ b∈p.support ∧ G.Adj a b ∧ s(a,b)∉p.edges

/-- Chord condition inherits to every actual induced subgraph. -/
theorem even_hole_free_induced (hG : EvenHoleFreeLiteral G) (S : Set V) :
    EvenHoleFreeLiteral (G.induce S) := by
  intro v p hp hpar
  let e : G.induce S ↪g G := SimpleGraph.Embedding.induce S
  let q := p.map e.toHom
  have hq : q.IsCycle := hp.map e.injective
  have hqpar : q.length%2=0 := by simpa [q] using hpar
  obtain ⟨a,b,ha,hb,hab,hn⟩ := hG q hq hqpar
  change a∈(p.map e.toHom).support at ha
  change b∈(p.map e.toHom).support at hb
  rw [Walk.support_map] at ha hb
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hb
  refine ⟨x,y,hx,hy,hab,?_⟩
  intro he
  apply hn
  change s(e x,e y)∈(p.map e.toHom).edges
  rw [Walk.edges_map]
  exact List.mem_map.mpr ⟨s(x,y),he,rfl⟩

/-- Split one actual simple cycle along a chord. Both resulting walks
    are simple cycles, so the first one is strictly shorter than p. -/
theorem shorter_cycle_of_chord {v a b : V} (p : G.Walk v v) (hp : p.IsCycle)
    (ha : a∈p.support) (hb : b∈p.support) (hadj : G.Adj a b)
    (hn : s(a,b)∉p.edges) :
    ∃ x : V, ∃ q : G.Walk x x, q.IsCycle ∧ q.length<p.length := by
  let c := p.rotate a ha
  have hc : c.IsCycle := (Walk.isCycle_rotate ha).mpr hp
  have hbc : b∈c.support := (Walk.mem_support_rotate_iff p a ha).mpr hb
  have hnc : s(a,b)∉c.edges := fun he =>
    hn ((p.rotate_edges a ha).perm.mem_iff.mp he)
  let r := c.takeUntil b hbc
  let t := c.dropUntil b hbc
  have heq : r.append t=c := c.take_spec hbc
  have hct : (r.append t).IsCycle := by rw [heq]; exact hc
  have hr : r.IsPath := hc.isPath_takeUntil hbc
  have ht : t.IsPath := hct.isPath_of_append_right (Walk.not_nil_of_ne hadj.ne)
  have hnr : s(b,a)∉r.edges := by
    intro he
    have hh : s(b,a)∈c.edges := c.edges_takeUntil_subset_edges hbc he
    have hs : s(b,a)=s(a,b) := Sym2.eq_swap
    exact hnc (hs ▸ hh)
  have hnt : s(a,b)∉t.edges := fun he => hnc (c.edges_dropUntil_subset_edges hbc he)
  let q := Walk.cons hadj.symm r
  let q' := Walk.cons hadj t
  have hq : q.IsCycle := (Walk.cons_isCycle_iff _ _).mpr ⟨hr,hnr⟩
  have hq' : q'.IsCycle := (Walk.cons_isCycle_iff _ _).mpr ⟨ht,hnt⟩
  have hlarge : 3≤q'.length := hq'.three_le_length
  have hsplit := congrArg (fun w : G.Walk a a => w.length) heq
  rw [Walk.length_append] at hsplit
  have hrot : c.length=p.length := Walk.length_rotate p a ha
  change 3≤t.length+1 at hlarge
  refine ⟨b,q,hq,?_⟩
  change r.length+1<p.length
  omega

/-- Existing alternating count checks every actual closed walk in a
    graph admitting the literal two-colouring. -/
theorem bipartite_closed_even (hB : BipartiteLiteral G)
    {v : V} (p : G.Walk v v) : p.length%2=0 := by
  obtain ⟨c,hc⟩ := (bipartite_literal_iff G).mp hB
  let col : V→Bool := fun x => decide (c x=0)
  have h2 : ∀ a b : Fin 2, a≠b → decide (a=0)≠decide (b=0) := by decide
  have hflip : ∀ {a b}, G.Adj a b → col a≠col b :=
    fun {a b} hab => h2 (c a) (c b) (hc a b hab)
  have hbal := alternating_balance col hflip p
  omega

/-- A shortest actual cycle in a bipartite even-hole-free graph must
    have a chord, contradicting its minimum length via the above split. -/
theorem bipartite_even_hole_free_acyclic
    (hB : BipartiteLiteral G) (hE : EvenHoleFreeLiteral G) :
    AcyclicLiteral G := by
  classical
  intro v p hp
  let C : Nat→Prop := fun n => ∃ x : V, ∃ q : G.Walk x x, q.IsCycle ∧ q.length=n
  have hne : ∃ n, C n := ⟨p.length,v,p,hp,rfl⟩
  obtain ⟨x,q,hq,hqlen⟩ := Nat.find_spec hne
  obtain ⟨a,b,ha,hb,hadj,hn⟩ := hE q hq (bipartite_closed_even hB q)
  obtain ⟨y,r,hr,hrlt⟩ := shorter_cycle_of_chord q hq ha hb hadj hn
  have hmin := Nat.find_min' hne (show C r.length from ⟨y,r,hr,rfl⟩)
  omega

variable [Fintype V]

theorem forest_le_bip (G : SimpleGraph V) : forestSize G≤bipSize G := by
  unfold forestSize
  apply csSup_le
  · refine ⟨0,∅,?_,by simp⟩
    intro v p hp
    exact (Finset.notMem_empty v.val v.property).elim
  · rintro n ⟨S,hA,rfl⟩
    exact bip_card_lower G (bipartite_of_cycles_even (fun p hp => (hA p hp).elim))

theorem bip_eq_forest_of_even_hole_free (hE : EvenHoleFreeLiteral G) :
    bipSize G=forestSize G := by
  obtain ⟨S,hB,hcard⟩ := maximum_bip_witness_exists G
  have hA := bipartite_even_hole_free_acyclic hB (even_hole_free_induced hE (S : Set V))
  have hle := forest_card_lower G hA
  rw [hcard] at hle
  exact le_antisymm hle (forest_le_bip G)

theorem even_hole_free_original_nat_of_edge (hE : EvenHoleFreeLiteral G)
    {u v : V} (hadj : G.Adj u v) :
    pathCoverNumber G+bipSize G+1≤2*forestSize G := by
  have hp := pathCover_succ_le_forest_of_edge hadj
  have hb := bip_eq_forest_of_even_hole_free hE
  omega

theorem even_hole_free_original_nat [Nontrivial V]
    (hG : G.Connected) (hE : EvenHoleFreeLiteral G) :
    pathCoverNumber G+bipSize G+1≤2*forestSize G := by
  obtain ⟨u,v,hne⟩ := exists_pair_ne V
  obtain ⟨p,_⟩ := hG.exists_isPath u v
  obtain ⟨w,hadj,r,_⟩ := Walk.exists_eq_cons_of_ne hne p
  exact even_hole_free_original_nat_of_edge hE hadj

theorem even_hole_free_original_ceiling [Nontrivial V]
    (hG : G.Connected) (hE : EvenHoleFreeLiteral G) :
    ⌈(((pathCoverNumber G : ℝ)+(bipSize G : ℝ)+1)/2)⌉≤(forestSize G : ℤ) :=
  literal_ceil_of_nat _ _ _ (even_hole_free_original_nat hG hE)

end FCWOW40EvenHole
