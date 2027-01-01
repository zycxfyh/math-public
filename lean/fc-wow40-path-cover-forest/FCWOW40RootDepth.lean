/- Root-path order using actual path lengths, without Mathlib Metric.
   Complements the literal finite spanning-tree existence theorem. -/
import FCWOW40LiteralSpanning

namespace FCWOW40RootDepth
open SimpleGraph FCWOW40BridgeFiber
variable {V : Type*} {T : SimpleGraph V}

theorem literal_path_unique (hA : AcyclicLiteral T) {u v : V}
    (p q : T.Walk u v) (hp : p.IsPath) (hq : q.IsPath) : p=q := by
  by_contra h
  obtain ⟨a,b,p',q',_,_,hc⟩ := hp.exists_isCycle_of_ne hq h
  exact hA (p'.append q'.reverse) hc

variable [DecidableEq V] {r : V}
variable (P : ∀ z : V, T.Walk r z) (hP : ∀ z, (P z).IsPath)
include hP

theorem root_prefix_eq (hA : AcyclicLiteral T) {a z : V}
    (ha : a∈(P z).support) : P a=(P z).takeUntil a ha :=
  literal_path_unique hA _ _ (hP a) ((hP z).takeUntil ha)

theorem root_prefix_length_le (hA : AcyclicLiteral T) {a z : V}
    (ha : a∈(P z).support) : (P a).length≤(P z).length := by
  rw [root_prefix_eq P hP hA ha]
  exact (P z).length_takeUntil_le_length ha

theorem root_prefix_length_lt (hA : AcyclicLiteral T) {a z : V}
    (ha : a∈(P z).support) (hn : a≠z) : (P a).length<(P z).length := by
  rw [root_prefix_eq P hP hA ha]
  exact Walk.length_takeUntil_lt_length ha hn

theorem adjacent_root_extends (hA : AcyclicLiteral T) {a b : V}
    (hab : T.Adj a b) : P b=(P a).concat hab ∨ P a=(P b).concat hab.symm := by
  by_cases hb : b∈(P a).support
  · have hp := root_prefix_eq P hP hA hb
    have hnot : a∉(P b).support := by
      rw [hp]
      exact Walk.endpoint_notMem_support_takeUntil (hP a) hb hab.ne
    exact Or.inr (literal_path_unique hA _ _ (hP a) ((hP b).concat hnot hab.symm))
  · exact Or.inl (literal_path_unique hA _ _ (hP b) ((hP a).concat hb hab))

theorem adjacent_root_lengths (hA : AcyclicLiteral T) {a b : V}
    (hab : T.Adj a b) :
    (P b).length=(P a).length+1 ∨ (P a).length=(P b).length+1 := by
  rcases adjacent_root_extends P hP hA hab with h|h
  · exact Or.inl (by rw [h,Walk.length_concat])
  · exact Or.inr (by rw [h,Walk.length_concat])

theorem lower_neighbor_is_penultimate (hA : AcyclicLiteral T) {a b : V}
    (hab : T.Adj a b) (hl : (P b).length<(P a).length) :
    b=(P a).penultimate := by
  rcases adjacent_root_extends P hP hA hab with h|h
  · rw [h,Walk.length_concat] at hl
    omega
  · rw [h,Walk.penultimate_concat]

theorem lower_neighbor_unique (hA : AcyclicLiteral T) {a b c : V}
    (hab : T.Adj a b) (hac : T.Adj a c)
    (hb : (P b).length<(P a).length) (hc : (P c).length<(P a).length) :
    b=c :=
  (lower_neighbor_is_penultimate P hP hA hab hb).trans
    (lower_neighbor_is_penultimate P hP hA hac hc).symm

/-- Two vertices on the same root path are comparable along it by their
    actual initial path lengths. The later one lies on the later segment. -/
theorem ordered_root_suffix (hA : AcyclicLiteral T) {a b z : V}
    (ha : a∈(P z).support) (hb : b∈(P z).support)
    (hle : (P a).length≤(P b).length) :
    b∈((P z).dropUntil a ha).support := by
  have hb' : b∈(((P z).takeUntil a ha).append ((P z).dropUntil a ha)).support := by
    rw [Walk.take_spec]
    exact hb
  have h : b∈((P z).takeUntil a ha).support ∨ b∈((P z).dropUntil a ha).support :=
    (Walk.mem_support_append_iff _ _).mp hb'
  rcases h with h|h
  · by_cases he : b=a
    · simpa [he] using ((P z).dropUntil a ha).start_mem_support
    · have hp : b∈(P a).support := by
        rw [root_prefix_eq P hP hA ha]
        exact h
      have hlt := root_prefix_length_lt P hP hA hp he
      omega
  · exact h

end FCWOW40RootDepth
