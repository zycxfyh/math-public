/- STATIC, uncompiled. Exact size bound for a finite strongly
   connected original Digraph under the original missing-neighbor cap. -/
import FCSullivanGraphLevel
namespace FCSullivanGraph
open FCSullivanLocal
variable {V : Type*}

theorem strong_cycle_order_bound [Fintype V] {G : Digraph V} {m L : Nat}
    (hm : 6 ≤ m) (hL : L=m+1 ∨ L=m+2) (h : ShortestClosed G L)
    (c : Fin L → V) (hinj : Function.Injective c)
    (hc : ∀ i, G.Adj (c i) (c (cyclicNext i)))
    (hcap : ∀ v, (nonNeighbors G v).card ≤ m-1)
    (hstrong : ∀ a b, Relation.ReflTransGen G.Adj a b) :
    Fintype.card V ≤ m+2 := by
  classical
  let i : Fin L := ⟨0,h.1.1⟩
  have hmiddle (v : V) : (∃ j, v=c j) ∨
      ((∀ j, v≠c j) ∧ (outOnCycle G c v).Nonempty ∧ (inOnCycle G c v).Nonempty) :=
    cycle_mutual_reach_middle hm hL h c hinj hc hcap v i
      (hstrong v (c i)) (hstrong (c i) v)
  let S : Finset V := (Finset.univ : Finset (Fin L)).image c
  have hS : S.card = L := by
    unfold S
    rw [Finset.card_image_of_injective _ hinj,Finset.card_fin]
  by_cases ha : ∀ v, ∃ j, v=c j
  · have hsub : (Finset.univ : Finset V) ⊆ S := by
      intro v _
      obtain ⟨j,hj⟩ := ha v
      exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,hj.symm⟩
    have hu := Finset.card_le_card hsub
    rw [Finset.card_univ,hS] at hu
    rcases hL with hL | hL <;> omega
  · obtain ⟨x,hx⟩ := Classical.not_forall.mp ha
    have hx' : ∀ j, x≠c j := fun j hj => hx ⟨j,hj⟩
    obtain ⟨_,hxO,hxI⟩ := (hmiddle x).resolve_left hx
    have hL' := mixed_forces_shorter hm hL h c hinj hc hcap x hx' hxO hxI
    have hsub : (Finset.univ : Finset V) ⊆ insert x S := by
      intro y _
      rcases hmiddle y with ⟨j,hj⟩ | ⟨hy,hyO,hyI⟩
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_image.mpr
          ⟨j,Finset.mem_univ _,hj.symm⟩))
      · have he := actual_mixed_unique hm hL' h c hinj hc hcap
          x y hx' hy hxO hxI hyO hyI
        exact Finset.mem_insert.mpr (Or.inl he.symm)
    have hxs : x ∉ S := by
      intro hxs
      obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hxs
      exact hx' j hj.symm
    have hu := Finset.card_le_card hsub
    rw [Finset.card_univ,Finset.card_insert_of_notMem hxs,hS] at hu
    omega

/-- Under explicit original IsFree and missing-cap hypotheses, every
    strongly connected finite native digraph containing a positive closed
    walk has at most m+2 vertices. No new SCC decomposition is assumed. -/
theorem original_strong_order_bound [Fintype V] (G : Digraph V) (m : Nat)
    (hm : 6 ≤ m) (hf : OriginalFree G m)
    (hcap : ∀ v, (nonNeighbors G v).card ≤ m-1)
    (hcyc : ∃ a, Relation.TransGen G.Adj a a)
    (hstrong : ∀ a b, Relation.ReflTransGen G.Adj a b) :
    Fintype.card V ≤ m+2 := by
  obtain ⟨L,hL,h,c,hinj,hc,_⟩ := shortest_cycle_under_missing_cap G m hm hf hcap hcyc
  exact strong_cycle_order_bound hm hL h c hinj hc hcap hstrong
end FCSullivanGraph
