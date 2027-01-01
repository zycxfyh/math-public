/- WOW40 cycle-transversal/deficiency certificate. Reuse the actual
   accepted literal FC quantities and local alternating-walk theorem.
   This is not a claim of the unrestricted conjecture. -/
import FCWOW40Ambient

namespace FCWOW40EvenHit
open SimpleGraph Finset FCWOW40Ambient FCWOW40BridgeFiber FCWOW40LocalShore

/-- D hits every even simple cycle with the native Walk semantics. -/
def EvenCycleHit {V : Type*} (G : SimpleGraph V) (D : Finset V) : Prop :=
  ∀ {v : V} (q : G.Walk v v), q.IsCycle → q.length % 2 = 0 →
    ∃ z ∈ q.support, z ∈ D

/-- Every actual closed walk in a two-colourable graph has even length. -/
theorem bip_closed_even {V : Type*} {G : SimpleGraph V}
    (h : BipartiteLiteral G) {v : V} (q : G.Walk v v) :
    q.length % 2 = 0 := by
  obtain ⟨c,hc⟩ := (bipartite_literal_iff G).mp h
  let B : V → Bool := fun z => decide (c z = 0)
  have hflip : ∀ {a b : V}, G.Adj a b → B a ≠ B b := by
    intro a b hab
    have hn := hc a b hab
    by_cases ha : c a = 0 <;> by_cases hb : c b = 0
    · exact (hn (ha.trans hb.symm)).elim
    · simp [B,ha,hb]
    · simp [B,ha,hb]
    · have ha0 : (c a).val ≠ 0 := fun he => ha (Fin.ext he)
      have hb0 : (c b).val ≠ 0 := fun he => hb (Fin.ext he)
      have hal := (c a).isLt
      have hbl := (c b).isLt
      exact (hn (Fin.ext (by omega))).elim
  have hbal := alternating_balance B hflip q
  omega

theorem bip_induced_subset {V : Type*} {G : SimpleGraph V}
    {R S : Finset V} (hRS : R ⊆ S)
    (h : BipartiteLiteral (G.induce (S : Set V))) :
    BipartiteLiteral (G.induce (R : Set V)) := by
  obtain ⟨c,hc⟩ := (bipartite_literal_iff _).mp h
  apply (bipartite_literal_iff _).mpr
  refine ⟨fun z => c ⟨z.val,hRS z.property⟩,?_⟩
  intro u v huv
  exact hc ⟨u.val,hRS u.property⟩ ⟨v.val,hRS v.property⟩ huv

variable {V : Type*} [DecidableEq V]

/-- If a set hits all even cycles of G, removing it from a bipartite
    induced subgraph leaves a genuine induced forest. -/
theorem bip_delete_even_hit {G : SimpleGraph V} {S D : Finset V}
    (hS : BipartiteLiteral (G.induce (S : Set V)))
    (hD : EvenCycleHit G D) :
    AcyclicLiteral (G.induce ((S \ D : Finset V) : Set V)) := by
  let R := S \ D
  have hRS : R ⊆ S := Finset.sdiff_subset
  have hb := bip_induced_subset hRS hS
  intro v q hq
  let e : G.induce (R : Set V) ↪g G := SimpleGraph.Embedding.induce _
  let p := q.map e.toHom
  have hp : p.IsCycle := hq.map e.injective
  have he : p.length % 2 = 0 := by simpa [p] using bip_closed_even hb q
  obtain ⟨z,hz,hzD⟩ := hD p hp he
  change z ∈ (q.map e.toHom).support at hz
  rw [Walk.support_map] at hz
  obtain ⟨w,_,rfl⟩ := List.mem_map.mp hz
  exact (mem_sdiff.mp w.property).2 hzD

variable [Fintype V]

/-- b(G)-f(G) is bounded by the cardinal of any even-cycle transversal,
    with no assumption about a block partition. -/
theorem bip_minus_forest_le_hit (G : SimpleGraph V) (D : Finset V)
    (hD : EvenCycleHit G D) : bipSize G ≤ forestSize G + D.card := by
  obtain ⟨S,hb,hs⟩ := maximum_bip_witness_exists G
  have hf := forest_card_lower G (bip_delete_even_hit hb hD)
  have hsub : S ⊆ (S \ D) ∪ D := by
    intro z hz
    by_cases hd : z ∈ D
    · exact mem_union.mpr (Or.inr hd)
    · exact mem_union.mpr (Or.inl (mem_sdiff.mpr ⟨hz,hd⟩))
  have hcard := Finset.card_le_card hsub
  have hu := Finset.card_union_le (S \ D) D
  omega

/-- A reusable exact sufficient condition expressed only through the
    original literal f,b,p and an actual even cycle hitting set. -/
theorem even_hit_original_nat (G : SimpleGraph V) (D : Finset V)
    (hD : EvenCycleHit G D) (hp : pathCoverNumber G+1+2*D.card ≤ bipSize G) :
    pathCoverNumber G+bipSize G+1 ≤ 2*forestSize G := by
  have hh := bip_minus_forest_le_hit G D hD
  omega

/-- A constructive deficiency certificate: a bipartite selection omitting at
    most o vertices, even cycles hit by at most e vertices, and a path
    cover saving at least 2e+o+1 edges. Cactus block paths supply this data
    by the separate combinatorial argument, not an assumed native classifier. -/
theorem cycle_deficiency_certificate (G : SimpleGraph V) (D T : Finset V)
    (P : Finset (Finset V)) (e o : Nat)
    (hD : EvenCycleHit G D) (he : D.card ≤ e)
    (hT : BipartiteLiteral (G.induce (T : Set V)))
    (ho : Fintype.card V ≤ T.card+o)
    (hP : IsPathCoverLiteral G P)
    (hcount : P.card+2*e+o+1 ≤ Fintype.card V) :
    pathCoverNumber G+bipSize G+1 ≤ 2*forestSize G := by
  have hb := bip_card_lower G hT
  have hp : pathCoverNumber G ≤ P.card := by
    unfold pathCoverNumber
    exact Nat.sInf_le ⟨P,rfl,hP⟩
  apply even_hit_original_nat G D hD
  omega

end FCWOW40EvenHit
