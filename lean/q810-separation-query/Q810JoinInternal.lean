import Q810Restriction

/-! Exact internal-edit distance for a graph join; no assumption on the edited subgraph inside A. -/
namespace Q810
open SimpleGraph
variable {V : Type*} [LinearOrder V]

def CrossComplete (G : SimpleGraph V) (A : Finset V) : Prop :=
  ∀ u v : V, u ∈ A → v ∉ A → G.Adj u v

theorem connected_of_cross_retained (G : SimpleGraph V) (A : Finset V)
    (hc : CrossComplete G A) (q : Query V)
    (ha : ∃ a ∈ q.kept, a ∈ A) (hb : ∃ b ∈ q.kept, b ∉ A) :
    connected G q := by
  classical
  obtain ⟨a,hat,haa⟩ := ha
  obtain ⟨b,hbt,hba⟩ := hb
  let I := G.induce (q.kept : Set V)
  let u : (q.kept : Set V) := ⟨q.left,q.left_mem⟩
  let v : (q.kept : Set V) := ⟨q.right,q.right_mem⟩
  let a₀ : (q.kept : Set V) := ⟨a,hat⟩
  let b₀ : (q.kept : Set V) := ⟨b,hbt⟩
  change I.Reachable u v
  by_cases hu : q.left ∈ A <;> by_cases hv : q.right ∈ A
  · have h₁ : I.Adj u b₀ := hc q.left b hu hba
    have h₂ : I.Adj b₀ v := (hc q.right b hv hba).symm
    exact h₁.reachable.trans h₂.reachable
  · exact SimpleGraph.Adj.reachable (G := I) (hc q.left q.right hu hv)
  · exact SimpleGraph.Adj.reachable (G := I) (hc q.right q.left hv hu).symm
  · have h₁ : I.Adj u a₀ := (hc a q.left haa hu).symm
    have h₂ : I.Adj a₀ v := hc a q.right haa hv
    exact h₁.reachable.trans h₂.reachable

variable [Fintype V]

theorem join_mismatch_subset (G H : SimpleGraph V) (A : Finset V)
    (hg : CrossComplete G A) (hh : CrossComplete H A)
    (hout : ∀ u v : V, u ∉ A → v ∉ A → (G.Adj u v ↔ H.Adj u v))
    {q : Query V} (hq : q ∈ mismatches G H) : q.kept ⊆ A := by
  classical
  intro b hb
  by_contra hba
  have hn := (mem_mismatches G H q).mp hq
  by_cases ha : ∃ a ∈ q.kept, a ∈ A
  · have hb' : ∃ b ∈ q.kept, b ∉ A := ⟨b,hb,hba⟩
    exact hn ⟨fun _ => connected_of_cross_retained H A hh q ha hb',
      fun _ => connected_of_cross_retained G A hg q ha hb'⟩
  · have he : G.induce (q.kept : Set V) = H.induce (q.kept : Set V) := by
      ext x y
      exact hout x.val y.val
        (fun hx => ha ⟨x.val,x.property,hx⟩)
        (fun hy => ha ⟨y.val,y.property,hy⟩)
    apply hn
    unfold connected
    rw [he]

theorem join_internal_exact (G H : SimpleGraph V) (A : Finset V)
    (hg : CrossComplete G A) (hh : CrossComplete H A)
    (hout : ∀ u v : V, u ∉ A → v ∉ A → (G.Adj u v ↔ H.Adj u v)) :
    distance G H = distance (G.induce (A : Set V)) (H.induce (A : Set V)) := by
  classical
  have hf : (mismatches G H).filter (fun q => q.kept ⊆ A) = mismatches G H := by
    ext q
    exact ⟨fun h => (Finset.mem_filter.mp h).1,
      fun h => Finset.mem_filter.mpr ⟨h,join_mismatch_subset G H A hg hh hout h⟩⟩
  rw [distance_restrict_count, hf] <;> rfl

end Q810
