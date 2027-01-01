import PendantCommon
import OPL181ExpandedNativeTerminal

namespace OPL181

open PendantExtension

variable {W : Type*}

/-- Consume the actual certified native maximum and longest-support
    theorem, not a new enumeration of the old 192-vertex graph.
    The new labels are injectively addressed and have cap t. -/
theorem extended_uniform_upper (owner : W → ExpandedVertex) (depth : W → Nat)
    (t : Nat)
    (hinj : ∀ u v, owner u=owner v → depth u=depth v → u=v)
    (hdepth : ∀ w, depth w<t)
    (p : List (ExpandedVertex ⊕ W)) (hn : p.Nodup)
    (hc : p.IsChain (PendantExtension.adj expandedAdj owner depth)) :
    p.length-1≤138+2*t :=
  uniform_upper expandedAdj owner depth t 138 hinj hdepth
    (fun q hq hc => concrete_path_upper q hq hc) p hn hc

theorem extended_uniform_five_ties_common
    (owner : W → ExpandedVertex) (depth : W → Nat) (t : Nat)
    (hinj : ∀ u v, owner u=owner v → depth u=depth v → u=v)
    (hdepth : ∀ w, depth w<t)
    (ps : List (List (ExpandedVertex ⊕ W))) (hcount : ps.length≤5)
    (hps : ∀ p∈ps, p.Nodup ∧
      p.IsChain (PendantExtension.adj expandedAdj owner depth) ∧ p.length-1=138+2*t) :
    ∃ a : ExpandedVertex, ∀ p∈ps, Sum.inl a∈p := by
  have hc : ∀ qs : List (List ExpandedVertex), qs.length≤5 →
      (∀ q∈qs, q.Nodup ∧ q.IsChain expandedAdj ∧ q.length-1=138) →
      ∃ a : ExpandedVertex, ∀ q∈qs, a∈q := by
    intro qs hs hq
    have hl : ∀ q∈qs, NativeLongestSupport q := by
      intro q hmem
      have h := hq q hmem
      exact support_138_longest q h.1 h.2.1 h.2.2
    obtain ⟨v,hv,hall⟩ := native_five_longest_common qs hs hl
    exact ⟨Sum.inl v,hall⟩
  exact uniform_ties_common expandedAdj owner depth t 138 5 hinj hdepth
    (fun q hq hc => concrete_path_upper q hq hc) (by decide) hc ps hcount hps

end OPL181
