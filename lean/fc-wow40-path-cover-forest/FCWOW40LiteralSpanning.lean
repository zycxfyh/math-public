/- Native finite spanning-forest construction, using the already accepted
   literal acyclicity predicate rather than unavailable old Acyclic root. -/
import FCWOW40CactusFundamental

namespace FCWOW40LiteralSpanning
open SimpleGraph Finset FCWOW40BridgeFiber
variable {V : Type*} [DecidableEq V] {G T : SimpleGraph V}

/-- If a particular undirected edge is exactly the edge on which a Boolean
    label changes, its actual multiplicity in a walk has endpoint parity. -/
theorem single_cross_count_parity (e : Sym2 V) (c : V → Bool)
    (hs : ∀ {a b}, G.Adj a b → (s(a,b)=e ↔ c a≠c b))
    {u v : V} (p : G.Walk u v) :
    p.edges.count e % 2 = (if c u=c v then 0 else 1) := by
  induction p with
  | nil => simp
  | @cons a b d hab p ih =>
    simp only [Walk.edges_cons,List.count_cons,beq_iff_eq,hs hab]
    cases ha : c a <;> cases hb : c b <;> cases hd : c d <;>
      simp [ha,hb,hd] at ih ⊢ <;> omega

/-- The actual graph obtained by adding one edge between distinct components
    is acyclic whenever the original graph was acyclic. -/
theorem literal_add_cross_acyclic (hT : AcyclicLiteral T) {u v : V}
    (hn : ¬T.Reachable u v) :
    AcyclicLiteral (T ⊔ SimpleGraph.fromEdgeSet {s(u,v)}) := by
  classical
  let U := T ⊔ SimpleGraph.fromEdgeSet {s(u,v)}
  let c : V → Bool := fun z => decide (T.Reachable u z)
  have hcu : c u=true := by
    change decide (T.Reachable u u)=true
    exact decide_eq_true Reachable.rfl
  have hcv : c v=false := by simp [c,hn]
  have hsame : ∀ {a b : V}, T.Adj a b → c a=c b := by
    intro a b hab
    have he : T.Reachable u a ↔ T.Reachable u b :=
      ⟨fun h => h.trans hab.reachable, fun h => h.trans hab.symm.reachable⟩
    by_cases h : T.Reachable u a
    · have h' : T.Reachable u b := he.mp h
      simp [c,h,h']
    · have h' : ¬T.Reachable u b := fun hh => h (he.mpr hh)
      simp [c,h,h']
  have hs : ∀ {a b}, U.Adj a b → (s(a,b)=s(u,v) ↔ c a≠c b) := by
    intro a b hab
    constructor
    · intro he
      rcases Sym2.eq_iff.mp he with ⟨ha,hb⟩|⟨ha,hb⟩
      · simp [ha,hb,hcu,hcv]
      · simp [ha,hb,hcu,hcv]
    · intro hne
      change T.Adj a b ∨ (SimpleGraph.fromEdgeSet {s(u,v)}).Adj a b at hab
      rcases hab with ht|hnw
      · exact (hne (hsame ht)).elim
      · change s(a,b)∈({s(u,v)} : Set (Sym2 V)) ∧ a≠b at hnw
        exact Set.mem_singleton_iff.mp hnw.1
  intro w p hp
  have hpar : p.edges.count s(u,v) % 2=0 := by
    simpa using single_cross_count_parity s(u,v) c hs p
  have hmax := hp.isCircuit.isTrail.count_edges_le_one s(u,v)
  have hzero : p.edges.count s(u,v)=0 := by omega
  have hnot := List.not_mem_of_count_eq_zero hzero
  have hall : ∀ e∈p.edges, e∈T.edgeSet := by
    intro e he
    have hmem := p.edges_subset_edgeSet he
    change e∈(T ⊔ SimpleGraph.fromEdgeSet {s(u,v)}).edgeSet at hmem
    rw [SimpleGraph.edgeSet_sup,SimpleGraph.edgeSet_fromEdgeSet] at hmem
    change e∈T.edgeSet ∨ (e∈({s(u,v)} : Set (Sym2 V)) ∧ e∉Sym2.diagSet) at hmem
    rcases hmem with ht|hf
    · exact ht
    · have hEq := Set.mem_singleton_iff.mp hf.1
      exact (hnot (hEq ▸ he)).elim
  exact hT (p.transfer T hall) (hp.transfer hall)

noncomputable def reached [Fintype V] (H : SimpleGraph V) (r : V) : Finset V := by
  classical
  exact univ.filter (fun z => H.Reachable r z)

theorem mem_reached [Fintype V] {H : SimpleGraph V} {r z : V} :
    z∈reached H r ↔ H.Reachable r z := by
  classical
  simp [reached]

/-- A finite connected simple graph has an actual connected acyclic
    spanning subgraph. Maximize the size of the root's reached vertex
    set; no enumeration of graph candidates is needed by the proof. -/
theorem exists_literal_spanning_tree [Fintype V] (hG : G.Connected) :
    ∃ T : SimpleGraph V, T≤G ∧ T.Connected ∧ AcyclicLiteral T := by
  classical
  obtain ⟨r⟩ := hG.nonempty
  let C : Set Nat := {n | ∃ H : SimpleGraph V, H≤G ∧ AcyclicLiteral H ∧
      (reached H r).card=n}
  have hbot : AcyclicLiteral (⊥ : SimpleGraph V) := by
    intro w p hp
    exact hp.not_nil (Walk.nil_of_bot p)
  have hne : C.Nonempty := ⟨_,⊥,bot_le,hbot,rfl⟩
  have hbd : BddAbove C := ⟨Fintype.card V,fun _ ⟨H,_,_,he⟩ =>
    he ▸ (reached H r).card_le_univ⟩
  obtain ⟨T,hTG,hTA,hcard⟩ := Nat.sSup_mem hne hbd
  have hall : ∀ z, T.Reachable r z := by
    intro z
    by_contra hn
    obtain ⟨p⟩ := hG r z
    let S : Set V := {w | T.Reachable r w}
    obtain ⟨d,_,hu,hv⟩ := p.exists_boundary_dart S Reachable.rfl hn
    change T.Reachable r d.fst at hu
    change ¬ T.Reachable r d.snd at hv
    have hno : ¬ T.Reachable d.fst d.snd := fun h => hv (hu.trans h)
    let U := T ⊔ SimpleGraph.fromEdgeSet {s(d.fst,d.snd)}
    have hTU : T≤U := le_sup_left
    have hUG : U≤G := by
      intro x y hxy
      change T.Adj x y ∨ (SimpleGraph.fromEdgeSet {s(d.fst,d.snd)}).Adj x y at hxy
      rcases hxy with h|h
      · exact hTG h
      · change s(x,y)∈({s(d.fst,d.snd)} : Set (Sym2 V)) ∧ x≠y at h
        have he := Set.mem_singleton_iff.mp h.1
        exact (G.adj_congr_of_sym2 he).mpr d.adj
    have hUA : AcyclicLiteral U := literal_add_cross_acyclic hTA hno
    have hnew : U.Adj d.fst d.snd := by
      change T.Adj d.fst d.snd ∨
        (SimpleGraph.fromEdgeSet {s(d.fst,d.snd)}).Adj d.fst d.snd
      apply Or.inr
      change s(d.fst,d.snd)∈({s(d.fst,d.snd)} : Set (Sym2 V)) ∧ d.fst≠d.snd
      exact ⟨by simp,d.adj.ne⟩
    have hSub : reached T r ⊆ reached U r := by
      intro w hw
      exact mem_reached.mpr ((mem_reached.mp hw).mono hTU)
    have hGood : d.snd∈reached U r :=
      mem_reached.mpr ((hu.mono hTU).trans hnew.reachable)
    have hBad : d.snd∉reached T r := fun hh => hv (mem_reached.mp hh)
    have hlt := Finset.card_lt_card ((Finset.ssubset_iff_of_subset hSub).mpr
      ⟨d.snd,hGood,hBad⟩)
    have hC : (reached U r).card∈C := ⟨U,hUG,hUA,rfl⟩
    have hmax := le_csSup hbd hC
    omega
  letI : Nonempty V := ⟨r⟩
  exact ⟨T,hTG,⟨fun x y => (hall x).symm.trans (hall y)⟩,hTA⟩

end FCWOW40LiteralSpanning
