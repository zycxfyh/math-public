-- Candidate qualification input: candidate. Cut edge set and local degree hypotheses are literal.
import P060Compression
import Mathlib.Combinatorics.SimpleGraph.Finite
open scoped BigOperators
open Finset
namespace P060
variable {I W : Type*} [DecidableEq I] [DecidableEq W]

def ByLeft (E : Finset (I×W)) (i : I) := E.filter (fun e => e.1=i)
def ByRight (E : Finset (I×W)) (w : W) := E.filter (fun e => e.2=w)

/-- No acyclicity needed for the cover bound: it applies to the
    cut edges of any linear forest, and more generally max degree two. -/
theorem edge_cover_bound {S : Finset I} {N : I → Finset W}
    {L : Finset I} {R : Finset W} (h : Covers S N L R)
    (E : Finset (I×W)) (hE : ∀ e ∈ E, e.1 ∈ S ∧ e.2 ∈ N e.1)
    (hl : ∀ i ∈ L, (ByLeft E i).card ≤ 2)
    (hr : ∀ w ∈ R, (ByRight E w).card ≤ 2) :
    E.card ≤ 2*(L.card+R.card) := by
  have hsub : E ⊆ L.biUnion (ByLeft E) ∪ R.biUnion (ByRight E) := by
    intro e he
    rcases hE e he with ⟨hi,hw⟩
    rcases h e.1 hi e.2 hw with hL|hR
    · exact mem_union.mpr (Or.inl (mem_biUnion.mpr
        ⟨e.1,hL,mem_filter.mpr ⟨he,rfl⟩⟩))
    · exact mem_union.mpr (Or.inr (mem_biUnion.mpr
        ⟨e.2,hR,mem_filter.mpr ⟨he,rfl⟩⟩))
  have h1 : (L.biUnion (ByLeft E)).card ≤ L.card*2 := by
    calc
      (L.biUnion (ByLeft E)).card ≤ ∑ i ∈ L,(ByLeft E i).card :=
        card_biUnion_le
      _ ≤ ∑ _i ∈ L,2 := sum_le_sum hl
      _ = L.card*2 := by simp
  have h2 : (R.biUnion (ByRight E)).card ≤ R.card*2 := by
    calc
      (R.biUnion (ByRight E)).card ≤ ∑ w ∈ R,(ByRight E w).card :=
        card_biUnion_le
      _ ≤ ∑ _w ∈ R,2 := sum_le_sum hr
      _ = R.card*2 := by simp
  have h3 := card_le_card hsub
  have h4 := card_union_le (L.biUnion (ByLeft E)) (R.biUnion (ByRight E))
  omega

/-- Ordinary SimpleGraph on the disjoint sides of an independent-set cut,
    with the arbitrary original graph retained on the outside. -/
def graph (H : SimpleGraph W) (N : I → Finset W) : SimpleGraph (I⊕W) where
  Adj x y := match x,y with
    | .inl _, .inl _ => False
    | .inl i, .inr w => w ∈ N i
    | .inr w, .inl i => w ∈ N i
    | .inr w, .inr w' => H.Adj w w'
  symm := ⟨by intro x y h; cases x <;> cases y <;> first | exact h | exact h.symm⟩
  loopless := ⟨by intro x; cases x <;> simp⟩

@[simp] lemma graph_left_right (H : SimpleGraph W) (N : I → Finset W)
    (i : I) (w : W) : (graph H N).Adj (.inl i) (.inr w) ↔ w ∈ N i := Iff.rfl

@[simp] lemma graph_left_left (H : SimpleGraph W) (N : I → Finset W)
    (i j : I) : ¬ (graph H N).Adj (.inl i) (.inl j) := by
  simp [graph]

@[simp] lemma graph_right_right (H : SimpleGraph W) (N : I → Finset W)
    (w z : W) : (graph H N).Adj (.inr w) (.inr z) ↔ H.Adj w z := Iff.rfl

section Native
variable [Fintype I] [Fintype W]

def CutEdges (F : SimpleGraph (I⊕W)) [DecidableRel F.Adj] : Finset (I×W) :=
  univ.filter (fun e => F.Adj (.inl e.1) (.inr e.2))

lemma left_count_le_degree (F : SimpleGraph (I⊕W)) [DecidableRel F.Adj]
    (i : I) : (ByLeft (CutEdges F) i).card ≤ F.degree (.inl i) := by
  let f : I×W → I⊕W := fun e => .inr e.2
  have hi : Set.InjOn f (ByLeft (CutEdges F) i : Set (I×W)) := by
    intro x hx y hy hxy
    have hx' := (mem_filter.mp (show x ∈ ByLeft (CutEdges F) i from hx)).2
    have hy' := (mem_filter.mp (show y ∈ ByLeft (CutEdges F) i from hy)).2
    exact Prod.ext (hx'.trans hy'.symm) (Sum.inr.inj hxy)
  have hsub : (ByLeft (CutEdges F) i).image f ⊆ F.neighborFinset (.inl i) := by
    intro z hz
    rcases mem_image.mp hz with ⟨e,he,rfl⟩
    rcases mem_filter.mp he with ⟨he',h⟩
    have hAdj := (mem_filter.mp he').2
    simpa [f,h] using hAdj
  rw [← F.card_neighborFinset_eq_degree, ← card_image_of_injOn hi]
  exact card_le_card hsub

lemma right_count_le_degree (F : SimpleGraph (I⊕W)) [DecidableRel F.Adj]
    (w : W) : (ByRight (CutEdges F) w).card ≤ F.degree (.inr w) := by
  let f : I×W → I⊕W := fun e => .inl e.1
  have hi : Set.InjOn f (ByRight (CutEdges F) w : Set (I×W)) := by
    intro x hx y hy hxy
    have hx' := (mem_filter.mp (show x ∈ ByRight (CutEdges F) w from hx)).2
    have hy' := (mem_filter.mp (show y ∈ ByRight (CutEdges F) w from hy)).2
    exact Prod.ext (Sum.inl.inj hxy) (hx'.trans hy'.symm)
  have hsub : (ByRight (CutEdges F) w).image f ⊆ F.neighborFinset (.inr w) := by
    intro z hz
    rcases mem_image.mp hz with ⟨e,he,rfl⟩
    rcases mem_filter.mp he with ⟨he',h⟩
    have hAdj := (mem_filter.mp he').2
    simpa [f,h] using hAdj.symm
  rw [← F.card_neighborFinset_eq_degree, ← card_image_of_injOn hi]
  exact card_le_card hsub

/-- The numerical conclusion of the compression applies to all native
    max-degree-two subgraphs of the terminal graph, on every outside graph. -/
theorem native_compressed_bound (N : I → Finset W) (a : ℕ)
    (hcap : ∀ i, (N i).card ≤ a) :
    ∃ M, Reach univ a N M ∧
      (∀ i,(M i).card ≤ a) ∧ mass univ M = mass univ N ∧
      (∀ w,col univ M w = col univ N w) ∧
      ∃ r, budget (a/2+1) r ≤ mass univ N ∧
        ∀ (H : SimpleGraph W) (F : SimpleGraph (I⊕W)) [DecidableRel F.Adj],
          F ≤ graph H M → (∀ v,F.degree v ≤ 2) →
          (CutEdges F).card ≤ 2*r := by
  obtain ⟨M,hM,hc,hm,hw,L,R,hcover,hbound⟩ :=
    compressed_cover (univ : Finset I) N a (fun i _ => hcap i)
  refine ⟨M,hM,fun i => hc i (mem_univ _),hm,hw,L.card+R.card,hbound,?_⟩
  intro H F inst hsub hdeg
  apply edge_cover_bound hcover
  · intro e he
    exact ⟨mem_univ _, (hsub (mem_filter.mp he).2)⟩
  · intro i hi
    exact (left_count_le_degree F i).trans (hdeg (.inl i))
  · intro w hw'
    exact (right_count_le_degree F w).trans (hdeg (.inr w))

end Native
end P060
