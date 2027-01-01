import OPL181ConcreteLeaf

namespace OPL181

/-- A typed continuation judgment. Its proof is an opaque reusable theorem;
    the native kernel need not normalize an entire prefix enumeration again. -/
def PrefixSafe (x : Vertex) (p : List Vertex) (fuel : Nat) : Prop :=
  ∀ q : List Vertex, q.length ≤ fuel →
    (p++q).Nodup → (p++q).IsChain (fun a b => b∈neighbors a) →
      routeCondition x (p++q) ∧ oneArmCondition x (p++q)

theorem prefix_safe_leaf (x y : Vertex) (r R : List Vertex) (B fuel : Nat)
    (hy : y∈R)
    (hclosed : ∀ u ∈ R, ∀ v ∈ neighbors u, v ∉ r++[y] → v∈R)
    (hcap : leafCap x y ((r++[y]).reverse[1]?) R B)
    (hbudget : arm x + pathWeight (r++[y]) + edgeBudget certificateEdges R + B ≤
      pruneThreshold (r++[y])) :
    PrefixSafe x (r++[y]) fuel := by
  intro q _ hn hc
  have hsep := List.nodup_append.mp hn
  have hav : ∀ v ∈ q, v ∉ r++[y] :=
    fun v hv hp => hsep.2.2 v hp v hv rfl
  have hj : (r++[y])++q = r++(y::q) := by simp [List.append_assoc]
  have hn' : (r++(y::q)).Nodup := hj ▸ hn
  have hc' : (r++(y::q)).IsChain (fun a b => b∈neighbors a) := hj ▸ hc
  have htailN := (List.nodup_append.mp hn').2.1
  have htailC := (List.isChain_split.mp hc').2
  rw [hj]
  exact concrete_leaf_cert x y r q R B hy hav htailN htailC hclosed hcap hbudget

/-- A branch requires the real stopping conditions and every legal next
    neighbor. No lookup table, branch-selection oracle or enumeration is assumed. -/
theorem prefix_safe_branch (x y : Vertex) (r : List Vertex) (fuel : Nat)
    (hstop : routeCondition x (r++[y]) ∧ oneArmCondition x (r++[y]))
    (hnext : ∀ z ∈ neighbors y, z ∉ r++[y] →
      PrefixSafe x ((r++[y])++[z]) fuel) :
    PrefixSafe x (r++[y]) (fuel+1) := by
  intro q hlen hn hc
  cases q with
  | nil => simpa using hstop
  | cons z t =>
    have hlen' : t.length ≤ fuel := by simp at hlen; omega
    have hsep := List.nodup_append.mp hn
    have hf : z ∉ r++[y] := fun hp => hsep.2.2 z hp z (by simp) rfl
    have hc' : (r++(y::z::t)).IsChain (fun a b => b∈neighbors a) := by
      simpa [List.append_assoc] using hc
    have hz := (List.isChain_append_cons_cons.mp hc').2.1
    have hnchild : (((r++[y])++[z])++t).Nodup := by
      simpa [List.append_assoc] using hn
    have hcchild : (((r++[y])++[z])++t).IsChain (fun a b => b∈neighbors a) := by
      simpa [List.append_assoc] using hc
    have hh := hnext z hz hf t hlen' hnchild hcchild
    simpa [List.append_assoc] using hh

theorem prefix_safe_zero (x : Vertex) (p : List Vertex)
    (h : routeCondition x p ∧ oneArmCondition x p) : PrefixSafe x p 0 := by
  intro q hq _ _
  have hn : q = [] := List.length_eq_zero_iff.mp (by omega)
  subst q
  simpa using h

/-- Once an actual root judgment is qualified, the existing 18-vertex
    nonrepetition theorem supplies exactly the original finite fuel 17. -/
theorem prefix_safe_root (x : Vertex) (h : PrefixSafe x [x] 17)
    (r : List Vertex) (hn : (x::r).Nodup)
    (hc : (x::r).IsChain (fun a b => b∈neighbors a)) :
    routeCondition x (x::r) ∧ oneArmCondition x (x::r) := by
  have hl := length_le_eighteen hn
  have hr : r.length ≤ 17 := by simp at hl; omega
  simpa using h r hr hn hc

end OPL181
