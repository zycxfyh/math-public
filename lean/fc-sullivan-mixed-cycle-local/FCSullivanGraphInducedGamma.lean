/- STATIC, uncompiled. Restrict the actual digraph to a finite subtype,
   preserving original IsFree and missing-neighbor inequalities. -/
import FCSullivanGraphGamma
namespace FCSullivanGraph
open Finset
variable {V : Type*}

def inducedDigraph (G : Digraph V) (S : Finset V) : Digraph S :=
  ⟨fun a b => G.Adj a.val b.val⟩

theorem induced_original_free {G : Digraph V} {m : Nat}
    (hf : OriginalFree G m) (S : Finset V) : OriginalFree (inducedDigraph G S) m := by
  intro n p hn hp hclose
  exact hf n (fun i => (p i).val) hn hp hclose

theorem induced_missing_le [Fintype V] (G : Digraph V) (S : Finset V) (v : S) :
    (nonNeighbors (inducedDigraph G S) v).card ≤ (nonNeighbors G v.val).card := by
  classical
  have hsub : (nonNeighbors (inducedDigraph G S) v).image Subtype.val ⊆
      nonNeighbors G v.val := by
    intro x hx
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hne,h1,h2⟩ := (mem_nonNeighbors (inducedDigraph G S) v w).mp hw
    exact (mem_nonNeighbors G v.val w.val).2
      ⟨fun he => hne (Subtype.ext he),h1,h2⟩
  have hh := Finset.card_le_card hsub
  rwa [Finset.card_image_of_injective _ Subtype.val_injective] at hh

theorem induced_missing_cap [Fintype V] (G : Digraph V) (S : Finset V) (m : Nat)
    (hcap : ∀ v, (nonNeighbors G v).card ≤ m-1) :
    ∀ v : S, (nonNeighbors (inducedDigraph G S) v).card ≤ m-1 :=
  fun v => (induced_missing_le G S v).trans (hcap v.val)

theorem induced_card [DecidableEq V] (S : Finset V) :
    Fintype.card S = S.card := Fintype.card_coe S

/-- Exact original gamma of the induced graph charges only a subset
    of ambient missing incidences rooted in the selected vertices. -/
theorem induced_gamma_le_rooted [Fintype V] (G : Digraph V) (S : Finset V) :
    2*originalNonEdgeCount (inducedDigraph G S) ≤
      ∑ v ∈ S, (nonNeighbors G v).card := by
  classical
  rw [twice_gamma_eq_missing_sum]
  calc
    ∑ v : S, (nonNeighbors (inducedDigraph G S) v).card ≤
        ∑ v : S, (nonNeighbors G v.val).card :=
      Finset.sum_le_sum (fun v _ => induced_missing_le G S v)
    _ = ∑ v ∈ S, (nonNeighbors G v).card := by
      rw [← Finset.attach_eq_univ]
      exact Finset.sum_attach S (fun v => (nonNeighbors G v).card)

end FCSullivanGraph
