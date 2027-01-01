/- Native parity reduction along actual simple-graph Walks.
   Reuses the accepted literal two-colourability definition and old-pin
   path decomposition API; no unavailable Bipartite module is imported. -/
import FCWOW40Ambient

namespace FCWOW40OddBipartite
open SimpleGraph FCWOW40Ambient
variable {V : Type*} {G : SimpleGraph V}

def EverySimpleCycleEven (G : SimpleGraph V) : Prop :=
  ∀ {v : V} (p : G.Walk v v), p.IsCycle → p.length % 2 = 0

variable [DecidableEq V]

/-- If all simple cycles are even, every actual walk can be replaced by
    a simple path with the same endpoints and length parity. -/
theorem parity_simple_path (he : EverySimpleCycleEven G)
    {u v : V} (p : G.Walk u v) :
    ∃ q : G.Walk u v, q.IsPath ∧ q.length % 2 = p.length % 2 := by
  induction p with
  | nil => exact ⟨Walk.nil,Walk.IsPath.nil,rfl⟩
  | @cons a b d hab p ih =>
    obtain ⟨q,hq,hpar⟩ := ih
    by_cases hu : a ∈ q.support
    · let r := q.takeUntil a hu
      let s := q.dropUntil a hu
      have hr : r.IsPath := hq.takeUntil hu
      have hs : s.IsPath := hq.dropUntil hu
      have hlen := congrArg (fun w : G.Walk b d => w.length) (q.take_spec hu)
      rw [Walk.length_append] at hlen
      change r.length+s.length=q.length at hlen
      let c : G.Walk a a := Walk.cons hab r
      have hclen : c.length=r.length+1 := rfl
      have hpos : r.length ≠ 0 := fun hz =>
        hab.ne (Walk.eq_of_length_eq_zero hz).symm
      have hcpar : c.length % 2 = 0 := by
        by_cases hlong : 3 ≤ c.length
        · have hc : c.IsCycle := Walk.isCycle_iff_isPath_tail_and_le_length.mpr
            ⟨by simpa [c] using hr,hlong⟩
          exact he c hc
        · omega
      exact ⟨s,hs,by rw [Walk.length_cons]; omega⟩
    · exact ⟨Walk.cons hab q,(Walk.cons_isPath_iff _ _).mpr ⟨hq,hu⟩,
        by simp only [Walk.length_cons]; omega⟩

theorem every_closed_even_of_cycles_even (he : EverySimpleCycleEven G)
    {v : V} (p : G.Walk v v) : p.length % 2 = 0 := by
  obtain ⟨q,hq,h⟩ := parity_simple_path he p
  have hnil := Walk.isPath_iff_nil.mp hq
  rw [hnil.length_eq_zero] at h
  omega

/-- Standard parity colouring, using one actual representative and one
    actual walk per connected component endpoint. No finite graph
    assumption and no chosen paths need be coherent beyond parity. -/
theorem bipartite_of_closed_even
    (he : ∀ {v : V} (p : G.Walk v v), p.length % 2 = 0) :
    BipartiteLiteral G := by
  classical
  have hex : ∀ C : G.ConnectedComponent, ∃ v : V, G.connectedComponentMk v = C := by
    intro C
    exact C.ind (fun v => ⟨v,rfl⟩)
  let rep : G.ConnectedComponent → V := fun C => Classical.choose (hex C)
  have hrep : ∀ C : G.ConnectedComponent, G.connectedComponentMk (rep C)=C :=
    fun C => Classical.choose_spec (hex C)
  let base : V → V := fun v => rep (G.connectedComponentMk v)
  have hr : ∀ v : V, G.Reachable (base v) v := fun v =>
    ConnectedComponent.exact (hrep (G.connectedComponentMk v))
  let w : ∀ v : V, G.Walk (base v) v := fun v => Classical.choice (hr v)
  let c : V → Fin 2 := fun v => ⟨(w v).length % 2,Nat.mod_lt _ (by decide)⟩
  refine (bipartite_literal_iff G).mpr ⟨c,?_⟩
  intro u v huv hcol
  have hb : base u=base v := congrArg rep (ConnectedComponent.sound huv.reachable)
  let q : G.Walk (base v) v := ((w u).concat huv).copy hb rfl
  have hp := he ((w v).reverse.append q)
  change ((w v).reverse.append (((w u).concat huv).copy hb rfl)).length % 2=0 at hp
  rw [Walk.length_append,Walk.length_reverse,Walk.length_copy,Walk.length_concat] at hp
  have hcolor : (w u).length % 2 = (w v).length % 2 := congrArg Fin.val hcol
  omega

theorem bipartite_of_cycles_even (he : EverySimpleCycleEven G) : BipartiteLiteral G :=
  bipartite_of_closed_even (fun p => every_closed_even_of_cycles_even he p)

end FCWOW40OddBipartite
