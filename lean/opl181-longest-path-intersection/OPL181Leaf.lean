import OPL181Budget

namespace OPL181

/-- A leaf may supply any closed superset R of the actual remaining component.
    No connected-component computation is assumed correct. -/
theorem suffix_contained (seen R : List Vertex) (y : Vertex)
    (q : List Vertex) (hy : y ∈ R)
    (havoid : ∀ v ∈ q, v ∉ seen)
    (hc : (y::q).IsChain (fun a b => b ∈ neighbors a))
    (hclosed : ∀ u ∈ R, ∀ v ∈ neighbors u, v ∉ seen → v ∈ R) :
    ∀ v ∈ y::q, v ∈ R := by
  induction q generalizing y with
  | nil => simpa using hy
  | cons z r ih =>
    have hpair := List.isChain_cons_cons.mp hc
    have hz := hclosed y hy z hpair.1 (havoid z (by simp))
    have htail := ih z hz (fun v hv => havoid v (by simp [hv])) hpair.2
    intro v hv
    rcases List.mem_cons.mp hv with h|h
    · subst v
      exact hy
    · exact htail v h

theorem miss_filter_mono (ms p q : List Vertex)
    (h : ∀ v ∈ p, v ∈ q) :
    (ms.filter (fun v => decide (v ∉ q))).length ≤
      (ms.filter (fun v => decide (v ∉ p))).length := by
  induction ms with
  | nil => simp
  | cons a ms ih =>
    by_cases hp : a ∈ p
    · have hq := h a hp
      simpa [hp,hq] using ih
    · by_cases hq : a ∈ q
      · simpa [hp,hq] using Nat.le_succ_of_le ih
      · simpa [hp,hq] using Nat.add_le_add_right ih 1

theorem missing_append_le (p q : List Vertex) :
    (missing (p++q)).length ≤ (missing p).length := by
  unfold missing
  exact miss_filter_mono marks p (p++q) (fun _ hv => by simp [hv])

def pruneThreshold (p : List Vertex) : Nat :=
  if (missing p).length ≤ 1 then 138 else 137

theorem goodLength_of_prefix (p q : List Vertex) (n : Nat)
    (h : n ≤ pruneThreshold p) : goodLength (p++q) n := by
  unfold pruneThreshold at h
  unfold goodLength
  by_cases hp : (missing p).length ≤ 1
  · rw [if_pos hp] at h
    exact ⟨h,fun _ => Nat.le_trans (missing_append_le p q) hp⟩
  · rw [if_neg hp] at h
    exact ⟨by omega,fun he => by omega⟩

/-- All suffix continuations in a closed remaining R satisfy the original
    length/mark bound if the explicitly checkable weight/endpoint budget does.
    The supplied endpoint allowance must dominate the legal stopping reward;
    a concrete consumer checks that separately. -/
theorem leaf_budget_good (es : List BudgetEdge)
    (hE : ∀ a b : Vertex, b ∈ neighbors a →
      ∃ e ∈ es, ((e.left=a ∧ e.right=b) ∨ (e.left=b ∧ e.right=a)) ∧
        e.cost = edgeWeight a b)
    (p seen R : List Vertex) (y : Vertex) (q : List Vertex)
    (hy : y∈R) (havoid : ∀ v ∈ q, v ∉ seen)
    (hn : (y::q).Nodup)
    (hc : (y::q).IsChain (fun a b => b∈neighbors a))
    (hclosed : ∀ u ∈ R, ∀ v ∈ neighbors u, v ∉ seen → v∈R)
    (reward : Vertex → Nat) (v : Vertex) (hv : v∈y::q)
    (c B : Nat) (hreward : ∀ w ∈ R, reward w ≤ B)
    (hbound : c + edgeBudget es R + B ≤ pruneThreshold p) :
    goodLength (p++q) (c + pathWeight (y::q) + reward v) := by
  have hR := suffix_contained seen R y q hy havoid hc hclosed
  have hw := pathWeight_le_edgeBudget es hE (y::q) R hn hc hR
  have hstop := hreward v (hR v hv)
  apply goodLength_of_prefix
  omega

end OPL181
