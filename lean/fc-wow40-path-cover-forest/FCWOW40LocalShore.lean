/- WOW40 local-girth shore lemma. Adapt the earlier collaborator's
   alternating_balance from FCWOW40Cycle (not native), while keeping the
   newly accepted literal Acyclic/Connected object and a cycle guard
   only on the actual supplied cell, not the ambient graph. -/
import FCWOW40BridgeFiber
import Init.Omega

namespace FCWOW40LocalShore
open SimpleGraph Finset FCWOW40BridgeFiber

def IndependentOn {V : Type*} (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v

def CycleGuardOn {V : Type*} (G : SimpleGraph V) (S : Finset V) (k : Nat) : Prop :=
  ∀ {v : V} (q : G.Walk v v), q.IsCycle →
    (∀ z ∈ q.support, z ∈ S) → 2*k < q.length

/-- The support guard is precisely the literal local induced-cycle guard:
    no strengthening to cycles outside the selected cell is introduced. -/
theorem cycleGuard_iff_induced {V : Type*} (G : SimpleGraph V) (S : Finset V) (k : Nat) :
    CycleGuardOn G S k ↔
      ∀ {v : ↥(S : Set V)} (q : (G.induce (S : Set V)).Walk v v),
        q.IsCycle → 2*k < q.length := by
  constructor
  · intro h v q hq
    let e : G.induce (S : Set V) ↪g G := SimpleGraph.Embedding.induce _
    let p := q.map e.toHom
    have hs : ∀ z ∈ p.support, z ∈ S := by
      intro z hz
      change z ∈ (q.map e.toHom).support at hz
      rw [Walk.support_map] at hz
      obtain ⟨w,_,rfl⟩ := List.mem_map.mp hz
      exact w.property
    simpa [p] using h p (hq.map e.injective) hs
  · intro h v p hp hs
    let r := p.induce (S : Set V) (fun z hz => hs z hz)
    have hrmap : (r.map (SimpleGraph.Embedding.induce (S : Set V)).toHom).IsCycle := by
      change ((p.induce (S : Set V) (fun z hz => hs z hz)).map
        (SimpleGraph.Embedding.induce (S : Set V)).toHom).IsCycle
      rw [Walk.map_induce]
      exact hp
    have hr : r.IsCycle := Walk.IsCycle.of_map hrmap
    have hlen : (r.map (SimpleGraph.Embedding.induce (S : Set V)).toHom).length = r.length :=
      Walk.length_map _ _
    change ((p.induce (S : Set V) (fun z hz => hs z hz)).map
      (SimpleGraph.Embedding.induce (S : Set V)).toHom).length = r.length at hlen
    rw [Walk.map_induce] at hlen
    exact hlen.symm ▸ h r hr

/-- For a closed alternating walk, exactly half its visited vertices
    (with the initial repeated vertex omitted) have each Boolean label. -/
theorem alternating_balance {V : Type*} {G : SimpleGraph V} (c : V → Bool)
    (h : ∀ {u v : V}, G.Adj u v → c u ≠ c v)
    {u v : V} (p : G.Walk u v) :
    2 * (p.support.tail.filter c).length + (if c u then 1 else 0) =
      p.length + (if c v then 1 else 0) := by
  induction p with
  | nil => simp
  | @cons a b d hab q ih =>
    have hneq := h hab
    have hs : (q.support.filter c).length =
        (q.support.tail.filter c).length + (if c b then 1 else 0) := by
      calc
        _ = ((b :: q.support.tail).filter c).length :=
          congrArg (fun l : List V => (l.filter c).length) q.cons_tail_support.symm
        _ = _ := by cases hb : c b <;> simp [hb, -Walk.cons_tail_support, Nat.add_comm]
    change 2 * (q.support.filter c).length + (if c a then 1 else 0) =
      q.length + 1 + (if c d then 1 else 0)
    rw [hs]
    cases ha : c a <;> cases hb : c b <;> simp [ha,hb] at hneq ih ⊢ <;> omega

/-- The ambient graph may contain arbitrarily short cycles outside
    the cell A ∪ B. Only the selected cycle is transported into that cell. -/
theorem small_shore_acyclic {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {k : Nat} (A B T : Finset V)
    (hguard : CycleGuardOn G (A ∪ B) k) (hTA : T ⊆ A)
    (hA : IndependentOn G A) (hB : IndependentOn G B)
    (ht : T.card ≤ k) :
    AcyclicLiteral (G.induce ((T ∪ B : Finset V) : Set V)) := by
  let S := T ∪ B
  let H := G.induce (S : Set V)
  let c : ↥(S : Set V) → Bool := fun v => decide (v.val ∈ T)
  have hflip : ∀ {u v : ↥(S : Set V)}, H.Adj u v → c u ≠ c v := by
    intro u v huv
    have hadj : G.Adj u.val v.val := huv
    by_cases hu : u.val ∈ T <;> by_cases hv : v.val ∈ T
    · exact (hA u.val (hTA hu) v.val (hTA hv) hadj).elim
    · simp [c,hu,hv]
    · simp [c,hu,hv]
    · have huB : u.val ∈ B := (mem_union.mp u.property).resolve_left hu
      have hvB : v.val ∈ B := (mem_union.mp v.property).resolve_left hv
      exact (hB u.val huB v.val hvB hadj).elim
  intro v q hq
  let e : H ↪g G := SimpleGraph.Embedding.induce _
  let p := q.map e.toHom
  have hp : p.IsCycle := hq.map e.injective
  have hs : ∀ z ∈ p.support, z ∈ A ∪ B := by
    intro z hz
    change z ∈ (q.map e.toHom).support at hz
    rw [Walk.support_map] at hz
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp hz
    have hw : w.val ∈ T ∪ B := w.property
    exact mem_union.mpr ((mem_union.mp hw).imp (fun h => hTA h) id)
  have hlong : 2*k < q.length := by
    simpa [p] using hguard p hp hs
  let L : List ↥(S : Set V) := q.support.tail.filter c
  have heq : q.length = 2*L.length := by
    have hh := alternating_balance c hflip q
    change 2*L.length + (if c v then 1 else 0) =
      q.length + (if c v then 1 else 0) at hh
    omega
  let K : List V := L.map (fun w : ↥(S : Set V) => w.val)
  have hnd : K.Nodup := List.Nodup.map Subtype.val_injective
    (List.Nodup.filter c hq.support_nodup)
  have hsub : K.toFinset ⊆ T := by
    intro z hz
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hz)
    have hc := (List.mem_filter.mp hu).2
    exact of_decide_eq_true hc
  have hh := Finset.card_le_card hsub
  have hK : K.length = L.length := by simp [K]
  rw [List.toFinset_card_of_nodup hnd,hK] at hh
  omega

end FCWOW40LocalShore
