/- STATIC, uncompiled. Charge lower, upper and actual shortest-cycle
   vertices to disjoint sums of non-neighbor cardinalities. -/
import FCSullivanGraphInducedGamma
namespace FCSullivanGraph
open Finset
open FCSullivanLocal
variable {V : Type*}

noncomputable def levelVertices [Fintype V] (G : Digraph V) {L : Nat}
    (c : Fin L → V) (k : Nat) : Finset V := by
  classical
  exact Finset.univ.filter (fun v => graphLevel G c v=k)

theorem mem_levelVertices [Fintype V] (G : Digraph V) {L : Nat}
    (c : Fin L → V) (k : Nat) (v : V) :
    v ∈ levelVertices G c k ↔ graphLevel G c v=k := by
  classical
  simp [levelVertices]

theorem cycle_image_missing_sum [Fintype V] {G : Digraph V} {L : Nat}
    (h : ShortestClosed G L) (c : Fin L → V) (hinj : Function.Injective c)
    (hc : ∀ i, G.Adj (c i) (c (cyclicNext i))) :
    L*(L-3) ≤ ∑ v ∈ (by classical exact (Finset.univ : Finset (Fin L)).image c), (nonNeighbors G v).card := by
  classical
  calc
    L*(L-3) = ∑ _ : Fin L, (L-3) := by
      simp [Finset.sum_const,nsmul_eq_mul,Finset.card_fin]
    _ ≤ ∑ i : Fin L, (nonNeighbors G (c i)).card :=
      Finset.sum_le_sum (fun i _ =>
        (inner_missing_card_lower c hinj i).trans
          (Finset.card_le_card (inner_missing_subset h c hinj hc i)))
    _ = ∑ v ∈ (Finset.univ : Finset (Fin L)).image c, (nonNeighbors G v).card :=
      (Finset.sum_image (f := fun v : V => (nonNeighbors G v).card)
        (s := (Finset.univ : Finset (Fin L))) hinj.injOn).symm

/-- Exact original gamma inequality for the two outer induced levels
    and the genuine cycle in the middle. Cross-layer missing pairs only
    improve this lower bound; a possible mixed vertex is not charged. -/
theorem level_gamma_budget [Fintype V] {G : Digraph V} {L : Nat}
    (h : ShortestClosed G L) (c : Fin L → V) (hinj : Function.Injective c)
    (hc : ∀ i, G.Adj (c i) (c (cyclicNext i))) :
    2*originalNonEdgeCount (inducedDigraph G (levelVertices G c 0)) +
    2*originalNonEdgeCount (inducedDigraph G (levelVertices G c 2)) +
      L*(L-3) ≤ 2*originalNonEdgeCount G := by
  classical
  let A := levelVertices G c 0
  let B := levelVertices G c 2
  let C := (Finset.univ : Finset (Fin L)).image c
  have hAB : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro v hvA hvB
    have hA := (mem_levelVertices G c 0 v).mp hvA
    have hB := (mem_levelVertices G c 2 v).mp hvB
    omega
  have hABC : Disjoint (A ∪ B) C := by
    apply Finset.disjoint_left.mpr
    intro v hv hvC
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hvC
    have h1 := cycle_level_one G c i
    rcases Finset.mem_union.mp hv with hvA|hvB
    · have hA := (mem_levelVertices G c 0 (c i)).mp hvA
      omega
    · have hB := (mem_levelVertices G c 2 (c i)).mp hvB
      omega
  let f : V → Nat := fun v => (nonNeighbors G v).card
  have hsum : (∑ v ∈ (A∪B)∪C, f v) ≤ ∑ v : V, f v :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
  rw [Finset.sum_union hABC,Finset.sum_union hAB] at hsum
  have hA := induced_gamma_le_rooted G A
  have hB := induced_gamma_le_rooted G B
  have hC := cycle_image_missing_sum h c hinj hc
  change L*(L-3) ≤ ∑ v ∈ C, f v at hC
  change 2*originalNonEdgeCount (inducedDigraph G A) ≤ ∑ v ∈ A, f v at hA
  change 2*originalNonEdgeCount (inducedDigraph G B) ≤ ∑ v ∈ B, f v at hB
  change (∑ v ∈ A, f v)+(∑ v ∈ B, f v)+(∑ v ∈ C, f v) ≤
    ∑ v : V, (nonNeighbors G v).card at hsum
  rw [← twice_gamma_eq_missing_sum G] at hsum
  exact (Nat.add_le_add (Nat.add_le_add hA hB) hC).trans hsum

end FCSullivanGraph
