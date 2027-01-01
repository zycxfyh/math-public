import OPL181ConcreteEdges

namespace OPL181

theorem pathWeight_join (r q : List Vertex) (y : Vertex) :
    pathWeight (r ++ (y::q)) =
      pathWeight (r ++ [y]) + pathWeight (y::q) := by
  induction r with
  | nil => simp [pathWeight]
  | cons x r ih =>
    cases r with
    | nil => simp [pathWeight]
    | cons z s =>
      change edgeWeight x z + pathWeight ((z::s) ++ (y::q)) =
        (edgeWeight x z + pathWeight ((z::s) ++ [y])) + pathWeight (y::q)
      omega

theorem getLastD_join (r q : List Vertex) (y x : Vertex) :
    (r ++ (y::q)).getLastD x = (y::q).getLastD y := by
  have hq : y::q ≠ [] := by simp
  simp only [List.getLastD_eq_getLast?,List.getLast?_append,
    List.getLast?_eq_some_getLast hq] <;> rfl

theorem last_mem_suffix (y : Vertex) (q : List Vertex) :
    (y::q).getLastD y ∈ y::q := by
  have hq : y::q ≠ [] := by simp
  rw [List.getLastD_eq_getLast?,List.getLast?_eq_some_getLast hq]
  exact List.getLast_mem hq

theorem last_mem_nonempty_tail (y : Vertex) (q : List Vertex) (hq : q ≠ []) :
    (y::q).getLastD y ∈ q := by
  rw [List.getLastD_eq_getLast?,List.getLast?_cons_of_ne_nil hq,
    List.getLast?_eq_some_getLast hq]
  exact List.getLast_mem hq

theorem goodLength_weaken (p : List Vertex) {m n : Nat}
    (h : goodLength p n) (hle : m ≤ n) : goodLength p m := by
  refine ⟨Nat.le_trans hle h.1,?_⟩
  intro he
  have hnle : n ≤ 138 := h.1
  have hn : n = 138 := by omega
  exact h.2 hn

/-- Concrete leaf budget is sufficient for both exact existing route predicates.
    Prefix ends in y; the old predecessor is derived from that actual prefix.
    A nonempty fresh continuation cannot end back at y, by Nodup. -/
theorem concrete_leaf_cert (x y : Vertex) (r q R : List Vertex) (B : Nat)
    (hy : y∈R) (havoid : ∀ v ∈ q, v ∉ r++[y])
    (hn : (y::q).Nodup)
    (hc : (y::q).IsChain (fun a b => b∈neighbors a))
    (hclosed : ∀ u ∈ R, ∀ v ∈ neighbors u, v ∉ r++[y] → v∈R)
    (hcap : leafCap x y ((r++[y]).reverse[1]?) R B)
    (hbudget : arm x + pathWeight (r++[y]) + edgeBudget certificateEdges R + B ≤
      pruneThreshold (r++[y])) :
    routeCondition x (r++(y::q)) ∧ oneArmCondition x (r++(y::q)) := by
  let v := (y::q).getLastD y
  have hv : v∈y::q := last_mem_suffix y q
  have hR := suffix_contained (r++[y]) R y q hy havoid hc hclosed
  have hvR := hR v hv
  have h0 := leaf_budget_good certificateEdges certificate_edge_witness
    (r++[y]) (r++[y]) R y q hy havoid hn hc hclosed (fun _ => B) v hv
    (arm x+pathWeight (r++[y])) B (fun _ _ => Nat.le_refl _) hbudget
  have hjoin : (r++[y])++q = r++(y::q) := by simp [List.append_assoc]
  rw [hjoin] at h0
  have hwhole : goodLength (r++(y::q)) (arm x+pathWeight (r++(y::q))+B) := by
    rw [pathWeight_join]
    simpa only [Nat.add_assoc] using h0
  have hlast : (r++(y::q)).getLastD x = v := getLastD_join r q y x
  constructor
  · unfold routeCondition
    dsimp only
    rw [hlast]
    intro ht hvx
    exact goodLength_weaken _ hwhole
      (Nat.add_le_add_left (hcap.1 v hvR ht hvx) _)
  · unfold oneArmCondition
    dsimp only
    rw [hlast]
    refine ⟨goodLength_weaken _ hwhole (by omega),?_⟩
    intro z hz hprev
    have hg : v≠y ∨ some z≠((r++[y]).reverse[1]?) := by
      by_cases hq : q=[]
      · subst q
        exact Or.inr hprev
      · apply Or.inl
        intro he
        have hvq : v∈q := last_mem_nonempty_tail y q hq
        exact (List.nodup_cons.mp hn).1 (he ▸ hvq)
    exact goodLength_weaken _ hwhole
      (Nat.add_le_add_left (hcap.2 v hvR z hz hg) _)

end OPL181
