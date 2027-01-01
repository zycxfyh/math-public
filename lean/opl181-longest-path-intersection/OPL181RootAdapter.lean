import OPL181PrefixSafe

namespace OPL181

/-- Recover the original finite Boolean certificate from opaque path proofs.
    The accepted enumeration soundness theorem is applied symbolically, not
    by reducing the entire list of prefixes. -/
theorem terminalOK_of_prefix_safe (x : Vertex) (h : PrefixSafe x [x] 17) :
    terminalOK x = true := by
  unfold terminalOK
  apply List.all_eq_true.mpr
  intro p hp
  change p ∈ enumerate neighbors 17 x [x] at hp
  obtain ⟨r,rfl,hn,hc,ha,hl⟩ :=
    enumerate_sound neighbors 17 x [x] (by simp) p hp
  exact decide_eq_true_eq.mpr (prefix_safe_root x h r hn hc)

/-- Converse using the already-native original finite prefix completeness. -/
theorem prefix_safe_of_terminalOK (x : Vertex) (h : terminalOK x = true) :
    PrefixSafe x [x] 17 := by
  intro q _ hn hc
  have hm : x::q ∈ paths x := all_prefix_complete neighbors x q hn hc
  change (paths x).all (fun p => decide (routeCondition x p ∧ oneArmCondition x p)) =
    true at h
  exact of_decide_eq_true ((List.all_eq_true.mp h) (x::q) hm)

theorem prefix_safe_iff_terminalOK (x : Vertex) :
    PrefixSafe x [x] 17 ↔ terminalOK x = true :=
  ⟨terminalOK_of_prefix_safe x,prefix_safe_of_terminalOK x⟩

/-- Exactly the three terminal-root obligations. No root is assumed proven here. -/
theorem terminal_prefix_safe_from_roots
    (hK : PrefixSafe 9 [9] 17) (hM : PrefixSafe 11 [11] 17)
    (hR : PrefixSafe 16 [16] 17) (x : Vertex) (hx : x∈terminals) :
    PrefixSafe x [x] 17 := by
  simp only [terminals,List.mem_cons,List.mem_nil_iff,or_false] at hx
  rcases hx with h|h|h
  · subst x; exact hK
  · subst x; exact hM
  · subst x; exact hR

theorem terminalOK_from_roots
    (hK : PrefixSafe 9 [9] 17) (hM : PrefixSafe 11 [11] 17)
    (hR : PrefixSafe 16 [16] 17) (x : Vertex) (hx : x∈terminals) :
    terminalOK x = true :=
  terminalOK_of_prefix_safe x (terminal_prefix_safe_from_roots hK hM hR x hx)

theorem weighted_prefix_from_roots
    (hK : PrefixSafe 9 [9] 17) (hM : PrefixSafe 11 [11] 17)
    (hR : PrefixSafe 16 [16] 17) (x : Vertex) (r : List Vertex)
    (hx : x∈terminals) (hn : (x::r).Nodup)
    (hc : (x::r).IsChain (fun a b => b∈neighbors a)) :
    routeCondition x (x::r) ∧ oneArmCondition x (x::r) :=
  prefix_safe_root x (terminal_prefix_safe_from_roots hK hM hR x hx) r hn hc

end OPL181
