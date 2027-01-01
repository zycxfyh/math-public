/- Closest vertex on an actual tree path, using the earlier native
   root-length order and unique lower-neighbor theorem. -/
import FCWOW40RootDepth

namespace FCWOW40RootAnchor
open SimpleGraph FCWOW40BridgeFiber FCWOW40RootDepth
variable {V : Type*} [DecidableEq V] {T : SimpleGraph V} {r : V}
variable (P : ∀ z : V, T.Walk r z) (hP : ∀ z, (P z).IsPath)
include hP

/-- An excluded lower predecessor forces a simple path to keep increasing.
    No return to a previous vertex is permitted by the actual IsPath. -/
theorem path_up_avoiding_parent (hA : AcyclicLiteral T)
    {a z : V} (p : T.Walk a z) (hp : p.IsPath) :
    ∀ {w : V}, T.Adj a w → (P w).length<(P a).length → w∉p.support →
      ∀ x∈p.support, x≠a → (P a).length<(P x).length := by
  induction p with
  | nil =>
    intro w _ _ _ x hx hn
    exact (hn (by simpa using hx)).elim
  | @cons a b z hab p ih =>
    intro w haw hlow hw x hx hxa
    obtain ⟨hpath,ha⟩ := (Walk.cons_isPath_iff hab p).mp hp
    have hb : b∈(Walk.cons hab p).support := by
      simp only [Walk.support_cons,List.mem_cons]
      exact Or.inr p.start_mem_support
    have hup : (P a).length<(P b).length := by
      rcases adjacent_root_lengths P hP hA hab with h|h
      · omega
      · have hblow : (P b).length<(P a).length := by omega
        have he := lower_neighbor_unique P hP hA hab haw hblow hlow
        exact (hw (he ▸ hb)).elim
    rw [Walk.support_cons,List.mem_cons] at hx
    have hx' := hx.resolve_left hxa
    by_cases hxb : x=b
    · subst x
      exact hup
    · exact lt_trans hup (ih hpath hab.symm hup ha x hx' hxb)

/-- If the starting vertex has minimal root-path length on a simple
    path, every other vertex on that path is strictly deeper. -/
theorem path_strict_from_minimum (hA : AcyclicLiteral T)
    {a z : V} (p : T.Walk a z) (hp : p.IsPath)
    (hmin : ∀ x∈p.support, (P a).length≤(P x).length) :
    ∀ x∈p.support, x≠a → (P a).length<(P x).length := by
  cases p with
  | nil =>
    intro x hx hn
    exact (hn (by simpa using hx)).elim
  | @cons a b z hab p =>
    obtain ⟨hpath,ha⟩ := (Walk.cons_isPath_iff hab p).mp hp
    have hb : b∈(Walk.cons hab p).support := by
      simp only [Walk.support_cons,List.mem_cons]
      exact Or.inr p.start_mem_support
    have hle := hmin b hb
    have hup : (P a).length<(P b).length := by
      rcases adjacent_root_lengths P hP hA hab with h|h <;> omega
    intro x hx hxa
    rw [Walk.support_cons,List.mem_cons] at hx
    have hx' := hx.resolve_left hxa
    by_cases hxb : x=b
    · subst x
      exact hup
    · exact lt_trans hup (path_up_avoiding_parent P hP hA p hpath
        hab.symm hup ha x hx' hxb)

omit hP in
/-- The actual subpath joining two supported vertices, in either direction. -/
theorem exists_path_within_support {u v a z : V} (p : T.Walk u v)
    (hp : p.IsPath) (ha : a∈p.support) (hz : z∈p.support) :
    ∃ q : T.Walk a z, q.IsPath ∧ ∀ x∈q.support, x∈p.support := by
  have hz' : z∈((p.takeUntil a ha).append (p.dropUntil a ha)).support := by
    rw [Walk.take_spec]
    exact hz
  rcases (Walk.mem_support_append_iff _ _).mp hz' with hl|hr
  · let q := (p.takeUntil a ha).reverse
    have hq : q.IsPath := (hp.takeUntil ha).reverse
    have hzq : z∈q.support := by simpa [q,Walk.support_reverse] using hl
    refine ⟨q.takeUntil z hzq,hq.takeUntil hzq,?_⟩
    intro x hx
    have hxq := q.support_takeUntil_subset_support hzq hx
    have hxp : x∈(p.takeUntil a ha).support := by
      simpa [q,Walk.support_reverse] using hxq
    exact p.support_takeUntil_subset_support ha hxp
  · let q := p.dropUntil a ha
    have hq : q.IsPath := hp.dropUntil ha
    refine ⟨q.takeUntil z hr,hq.takeUntil hr,?_⟩
    intro x hx
    exact p.support_dropUntil_subset_support ha (q.support_takeUntil_subset_support hr hx)

/-- A minimum-depth vertex is unique, is an ancestor of every supported
    vertex, and the deeper segment of the root path is contained in the
    original simple path. The minimum exists by bounded-free Nat.find. -/
theorem nearest_path_anchor (hA : AcyclicLiteral T)
    {u v : V} (p : T.Walk u v) (hp : p.IsPath) :
    ∃ a∈p.support, (∀ z∈p.support, (P a).length≤(P z).length) ∧
      (∀ z∈p.support, z≠a → (P a).length<(P z).length) ∧
      (∀ z∈p.support, a∈(P z).support ∧
        ∀ b∈(P z).support, (P a).length≤(P b).length → b∈p.support) := by
  classical
  let R : Nat→Prop := fun n => ∃ a∈p.support, (P a).length=n
  have hne : ∃ n, R n := ⟨(P u).length,u,p.start_mem_support,rfl⟩
  obtain ⟨a,ha,hlen⟩ := Nat.find_spec hne
  have hmin : ∀ z∈p.support, (P a).length≤(P z).length := by
    intro z hz
    rw [hlen]
    exact Nat.find_min' hne (show R (P z).length from ⟨z,hz,rfl⟩)
  have hseg : ∀ z∈p.support, ∃ q : T.Walk a z,
      q.IsPath ∧ (∀ x∈q.support, x∈p.support) ∧
      (∀ x∈q.support, x≠a → (P a).length<(P x).length) := by
    intro z hz
    obtain ⟨q,hq,hsub⟩ := exists_path_within_support p hp ha hz
    exact ⟨q,hq,hsub,path_strict_from_minimum P hP hA q hq
      (fun x hx => hmin x (hsub x hx))⟩
  refine ⟨a,ha,hmin,?_,?_⟩
  · intro z hz hza
    obtain ⟨q,_,_,hh⟩ := hseg z hz
    exact hh z q.end_mem_support hza
  · intro z hz
    obtain ⟨q,hq,hsub,hstrict⟩ := hseg z hz
    have hn := hq.support_nodup
    rw [← q.cons_tail_support] at hn
    have hnot : a∉q.support.tail := (List.nodup_cons.mp hn).1
    have hdis : (P a).support.Disjoint q.support.tail := by
      rw [List.disjoint_left]
      intro x hx hxt
      have hxa : x≠a := fun h => hnot (h ▸ hxt)
      have hxq : x∈q.support := by
        rw [← q.cons_tail_support]
        exact List.mem_cons_of_mem _ hxt
      have hl := root_prefix_length_le P hP hA hx
      have hlt := hstrict x hxq hxa
      omega
    have happ : ((P a).append q).IsPath :=
      (Walk.isPath_append _ _).mpr ⟨hP a,hq.tail,hdis⟩
    have he := literal_path_unique hA (P z) ((P a).append q) (hP z) happ
    refine ⟨?_,?_⟩
    · rw [he]
      exact Walk.support_subset_support_append_left _ _ (P a).end_mem_support
    · intro b hb hdepth
      rw [he] at hb
      rcases (Walk.mem_support_append_iff _ _).mp hb with hl|hr
      · by_cases hba : b=a
        · simpa [hba] using ha
        · have hlt := root_prefix_length_lt P hP hA hl hba
          omega
      · exact hsub b hr

end FCWOW40RootAnchor
