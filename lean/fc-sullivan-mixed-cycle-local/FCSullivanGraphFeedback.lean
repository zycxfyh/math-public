/- STATIC, uncompiled. Exact original Sullivan feedback witness, in the
   subclass m≥6 with at most m−1 non-neighbors at every vertex.
   Only this additional hypothesis is claimed, not unrestricted Sullivan. -/
import FCSullivanGraphCompose
namespace FCSullivanGraph
open Finset FCSullivanLocal
universe u

/-- Strong induction over cardinality of the vertex type. The induction
    hypothesis ranges over every finite type in this universe, so it
    applies to the two actual induced subtype digraphs. -/
theorem capped_feedback_bound_aux (m : Nat) (hm : 6 ≤ m) (n : Nat) :
    ∀ (V : Type u) [Fintype V] (G : Digraph V), Fintype.card V=n →
      OriginalFree G m → (∀ v, (nonNeighbors G v).card ≤ m-1) →
      ∃ F : Finset (V × V), (m+1)*(m-2)*F.card ≤ 2*originalNonEdgeCount G ∧
        OriginalAcyclic (originalDeleteArcs G F) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V inst G hn hf hcap
    classical
    by_cases hcyc : ∃ a, Relation.TransGen G.Adj a a
    · obtain ⟨L,hL,h,c,hinj,hc,_⟩ :=
        shortest_cycle_under_missing_cap G m hm hf hcap hcyc
      let i : Fin L := ⟨0,h.1.1⟩
      let A := levelVertices G c 0
      let B := levelVertices G c 2
      have hltA : Fintype.card A < n := by
        rw [← hn]
        exact outer_level_card_lt G c i 0 (by decide)
      have hltB : Fintype.card B < n := by
        rw [← hn]
        exact outer_level_card_lt G c i 2 (by decide)
      obtain ⟨FA,hFA,hA⟩ := ih (Fintype.card A) hltA A (inducedDigraph G A) rfl
        (induced_original_free hf A) (induced_missing_cap G A m hcap)
      obtain ⟨FB,hFB,hB⟩ := ih (Fintype.card B) hltB B (inducedDigraph G B) rfl
        (induced_original_free hf B) (induced_missing_cap G B m hcap)
      obtain ⟨F,hF,hacyc⟩ := compose_outer_repairs hm hL h c hinj hc hcap FA FB hA hB
      have hcycle : (m+1)*(m-2) ≤ L*(L-3) :=
        Nat.mul_le_mul (by omega) (by omega)
      have hbudget := level_gamma_budget h c hinj hc
      refine ⟨F,?_,hacyc⟩
      calc
        (m+1)*(m-2)*F.card ≤ (m+1)*(m-2)*(FA.card+FB.card+1) :=
          Nat.mul_le_mul_left ((m+1)*(m-2)) hF
        _ = (m+1)*(m-2)*FA.card + (m+1)*(m-2)*FB.card + (m+1)*(m-2) := by
          simp only [Nat.mul_add,Nat.mul_one]
        _ ≤ 2*originalNonEdgeCount (inducedDigraph G A) +
            2*originalNonEdgeCount (inducedDigraph G B) + L*(L-3) :=
          Nat.add_le_add (Nat.add_le_add hFA hFB) hcycle
        _ ≤ 2*originalNonEdgeCount G := hbudget
    · have ha : OriginalAcyclic G := fun x hp => hcyc ⟨x,hp⟩
      exact ⟨∅,by simp,acyclic_empty_deletion ha⟩

theorem capped_sullivan_feedback {V : Type u} [Fintype V] (G : Digraph V)
    (m : Nat) (hm : 6 ≤ m) (hf : OriginalFree G m)
    (hcap : ∀ v, (nonNeighbors G v).card ≤ m-1) :
    ∃ F : Finset (V × V), (m+1)*(m-2)*F.card ≤ 2*originalNonEdgeCount G ∧
      OriginalAcyclic (originalDeleteArcs G F) :=
  capped_feedback_bound_aux m hm (Fintype.card V) V G rfl hf hcap

/-- Same literal conclusion as FC Sullivan variant L129–131 with m=k+3,
    under the explicit extra guards k≥3 and per-vertex non-neighbor cap. -/
theorem original_sullivan_capped_variant {V : Type} [Fintype V] (G : Digraph V)
    (k : Nat) (hk : 3 ≤ k) (hf : OriginalFree G (k+3))
    (hcap : ∀ v, (nonNeighbors G v).card ≤ k+2) :
    ∃ F : Finset (V × V),
      (k+4)*(k+1)*F.card ≤ 2*(G.toSimpleGraphInclusiveᶜ).edgeSet.ncard ∧
      (∀ v, ¬ Relation.TransGen
        (fun a b => G.Adj a b ∧ (a,b) ∉ F) v v) := by
  have hm : 6 ≤ k+3 := by omega
  have hcap' : ∀ v, (nonNeighbors G v).card ≤ k+3-1 := by
    intro v
    have hh := hcap v
    omega
  obtain ⟨F,hF,hA⟩ := capped_sullivan_feedback G (k+3) hm hf hcap'
  refine ⟨F,?_,hA⟩
  have h1 : k+3+1=k+4 := by omega
  have h2 : k+3-2=k+1 := by omega
  rw [h1,h2] at hF
  exact hF

end FCSullivanGraph
