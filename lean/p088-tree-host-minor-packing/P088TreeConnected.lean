import P088TreeRoot
import P088RootedRegions
import Mathlib.Data.Finset.Max

namespace P088
open SimpleGraph

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}

/-- In the suffix from ancestor w, all remaining vertices descend from w. -/
theorem suffix_descendant (hG : G.IsTree) (r : V) {w y x : V}
    (hwy : Ancestor hG r w y)
    (hx : x ∈ ((treePath hG r y).dropUntil w hwy).support) :
    Ancestor hG r w x := by
  let p := treePath hG r y
  have hxy : Ancestor hG r x y := p.support_dropUntil_subset_support hwy hx
  rcases ancestor_chain hG r hwy hxy with h | h
  · exact h
  · by_cases he : x = w
    · subst x
      exact ancestor_refl hG r w
    · have hxp : x ∈ (p.takeUntil w hwy).support := by
        change x ∈ ((treePath hG r y).takeUntil w hwy).support
        rw [ancestor_take hG r hwy]
        exact h
      have hpath : ((p.takeUntil w hwy).append (p.dropUntil w hwy)).IsPath := by
        rw [p.take_spec hwy]
        exact treePath_isPath hG r y
      exact False.elim (hpath.ne_of_mem_support_of_append he hxp hx rfl)

/-- Last common ancestor belongs to the native path between the two endpoints.
    We select a deepest common vertex from the intersection of the two finite
    root path supports; no finiteness of the ambient tree is needed here. -/
theorem common_ancestor_on_path (hG : G.IsTree) (r a b : V) :
    ∃ w, Ancestor hG r w a ∧ Ancestor hG r w b ∧ w ∈ (treePath hG a b).support := by
  classical
  let p := treePath hG r a
  let q := treePath hG r b
  let C := p.support.toFinset ∩ q.support.toFinset
  have hC : C.Nonempty := ⟨r, by simp [C,p,q]⟩
  obtain ⟨w, hw, hmax⟩ := Finset.exists_max_image C
    (fun x => (treePath hG r x).length) hC
  have ha : Ancestor hG r w a := by
    simpa [C,p,Ancestor] using (Finset.mem_inter.mp hw).1
  have hb : Ancestor hG r w b := by
    simpa [C,q,Ancestor] using (Finset.mem_inter.mp hw).2
  let l := p.dropUntil w ha
  let m := q.dropUntil w hb
  have hl : l.IsPath := (treePath_isPath hG r a).dropUntil ha
  have hm : m.IsPath := (treePath_isPath hG r b).dropUntil hb
  have hwnot : w ∉ m.support.tail := by
    have hn : (w :: m.support.tail).Nodup := by
      rw [m.cons_tail_support]
      exact hm.support_nodup
    exact (List.nodup_cons.mp hn).1
  have hdis : l.reverse.support.Disjoint m.support.tail := by
    intro x hx hy
    have hx' : x ∈ l.support := by simpa using hx
    have hy' : x ∈ m.support := List.mem_of_mem_tail hy
    have hxw : x ≠ w := fun he => hwnot (he ▸ hy)
    have hwx := suffix_descendant hG r ha hx'
    have hxC : x ∈ C := by
      have h1 := p.support_dropUntil_subset_support ha hx'
      have h2 := q.support_dropUntil_subset_support hb hy'
      exact Finset.mem_inter.mpr ⟨by simpa using h1, by simpa using h2⟩
    exact (not_lt_of_ge (hmax x hxC)) (ancestor_length_lt hG r hwx (Ne.symm hxw))
  have hpath : (l.reverse.append m).IsPath := by
    rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_append, List.nodup_append']
    exact ⟨hl.reverse.support_nodup, hm.support_nodup.tail, hdis⟩
  refine ⟨w,ha,hb,?_⟩
  rw [← treePath_unique hG _ hpath, SimpleGraph.Walk.mem_support_append_iff]
  exact Or.inl l.reverse.end_mem_support

/-- Ancestor intervals are native tree paths in the original graph. -/
theorem ancestor_interval_path (hG : G.IsTree) (r : V) {a x b : V}
    (hax : Ancestor hG r a x) (hxb : Ancestor hG r x b) :
    x ∈ (treePath hG a b).support := by
  have hab := ancestor_trans hG r hax hxb
  let p := treePath hG r b
  let q := p.dropUntil a hab
  have hq : q.IsPath := (treePath_isPath hG r b).dropUntil hab
  rw [← treePath_unique hG q hq]
  by_cases he : x = a
  · subst x
    exact q.start_mem_support
  · have hx : x ∈ p.support := hxb
    rw [← p.take_spec hab, SimpleGraph.Walk.mem_support_append_iff] at hx
    rcases hx with hx | hx
    · have hxa : Ancestor hG r x a := by
        change x ∈ ((treePath hG r b).takeUntil a hab).support at hx
        rwa [ancestor_take hG r hab] at hx
      exact False.elim (he (ancestor_antisymm hG r hxa hax))
    · exact hx

/-- Every nonempty walk-connected region of a finite tree has a least
    ancestor. This is not assumed as an additional property of its sets. -/
theorem connected_has_top [Fintype V] (hG : G.IsTree) (r : V)
    (S : Set V) (hS : WalkConnected G S) :
    ∃ a ∈ S, ∀ y ∈ S, Ancestor hG r a y := by
  classical
  let U := (Finset.univ : Finset V).filter (fun x => x ∈ S)
  obtain ⟨v,hv⟩ := hS.1
  have hU : U.Nonempty := ⟨v,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv⟩⟩
  obtain ⟨a,ha,hmin⟩ := Finset.exists_min_image U (fun x => (treePath hG r x).length) hU
  have haS : a ∈ S := (Finset.mem_filter.mp ha).2
  refine ⟨a,haS,?_⟩
  intro b hb
  obtain ⟨w,hwa,hwb,hw⟩ := common_ancestor_on_path hG r a b
  have hwS := connected_treePath_mem hG hS haS hb hw
  have hwU : w ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hwS⟩
  have he : w = a := by
    by_contra hne
    exact (not_lt_of_ge (hmin w hwU)) (ancestor_length_lt hG r hwa hne)
  exact he ▸ hwb

/-- Rooted-region minmax applied to arbitrary finite families of native
    connected vertex regions in an actual finite simple tree. -/
theorem tree_region_transversal [Fintype V] {I : Type*} [DecidableEq I]
    (hG : G.IsTree) (r : V) (S : I → Set V) (hS : ∀ i, WalkConnected G (S i))
    (F : Finset I) (k : ℕ)
    (hn : ∀ P : Finset I, P ⊆ F →
      (∀ i ∈ P, ∀ j ∈ P, i ≠ j → Disjoint (S i) (S j)) → P.card < k) :
    ∃ X : Finset V, X.card < k ∧ ∀ j ∈ F, ∃ x ∈ X, x ∈ S j := by
  classical
  letI : PartialOrder V := rootOrder hG r
  choose a ha ht using (fun i => connected_has_top hG r (S i) (hS i))
  have hh : StrictMono (fun x => (treePath hG r x).length) :=
    fun x y h => ancestor_length_lt hG r h.le (ne_of_lt h)
  have hchain : ∀ {x a b : V}, a ≤ x → b ≤ x → a ≤ b ∨ b ≤ a :=
    fun h1 h2 => ancestor_chain hG r h1 h2
  have hinterval : ∀ i x y, y ∈ S i → a i ≤ x → x ≤ y → x ∈ S i := by
    intro i x y hy hx1 hx2
    exact connected_treePath_mem hG (hS i) (ha i) hy (ancestor_interval_path hG r hx1 hx2)
  exact rooted_region_transversal S a (fun x => (treePath hG r x).length)
    hh hchain ha ht hinterval F k hn

/-- Direct native induced-graph consumer (no custom connectedness input). -/
theorem tree_induced_transversal [Fintype V] {I : Type*} [DecidableEq I]
    (hG : G.IsTree) (r : V) (S : I → Set V) (hS : ∀ i, (G.induce (S i)).Connected)
    (F : Finset I) (k : ℕ)
    (hn : ∀ P : Finset I, P ⊆ F →
      (∀ i ∈ P, ∀ j ∈ P, i ≠ j → Disjoint (S i) (S j)) → P.card < k) :
    ∃ X : Finset V, X.card < k ∧ ∀ j ∈ F, ∃ x ∈ X, x ∈ S j :=
  tree_region_transversal hG r S (fun i => native_connected_walk (S i) (hS i)) F k hn

end P088
