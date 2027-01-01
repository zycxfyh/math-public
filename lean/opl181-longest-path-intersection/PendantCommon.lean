import PendantBounds

namespace PendantExtension

variable {V W : Type*}

/-- A path meeting the old graph and containing a new tag contains
    that tag's owner in the old projection. The anchor may occur on
    either side of the tag; no assumption on where the path starts. -/
theorem owner_mem_project (r : V → V → Prop) (owner : W → V)
    (depth : W → Nat) (hr : ∀ a b, r a b → r b a)
    (p : List (V ⊕ W)) (hc : p.IsChain (adj r owner depth))
    (ho : ∃ a : V, Sum.inl a∈p) (w : W) (hw : Sum.inr w∈p) :
    owner w∈project p := by
  apply (project_mem p (owner w)).2
  obtain ⟨pre,post,he⟩ := List.append_of_mem hw
  rw [he] at hc ho ⊢
  have hs := List.isChain_split.mp hc
  by_cases hpost : ∃ a : V, Sum.inl a∈post
  · obtain ⟨a,ha,hae⟩ := first_old_owner r owner depth post w hs.2 hpost
    have hmem : Sum.inl (owner w)∈post := by simpa [hae] using ha
    exact List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ hmem))
  · have hpre : ∃ a : V, Sum.inl a∈pre := by
      obtain ⟨a,ha⟩ := ho
      rcases List.mem_append.mp ha with h|h
      · exact ⟨a,h⟩
      · rcases List.mem_cons.mp h with h|h
        · cases h
        · exact False.elim (hpost ⟨a,h⟩)
    have hrev : (Sum.inr w::pre.reverse).IsChain (adj r owner depth) := by
      have h : (pre++[Sum.inr w]).reverse.IsChain (adj r owner depth) :=
        List.isChain_reverse.mpr (hs.1.imp (adj_symm r owner depth hr))
      simpa [List.reverse_append] using h
    have hrpre : ∃ a : V, Sum.inl a∈pre.reverse := by
      obtain ⟨a,ha⟩ := hpre
      exact ⟨a,by simpa using ha⟩
    obtain ⟨a,ha,hae⟩ := first_old_owner r owner depth pre.reverse w hrev hrpre
    have hmem : Sum.inl (owner w)∈pre := by simpa [hae] using ha
    exact List.mem_append.mpr (Or.inl hmem)

/-- Intersection is preserved in BOTH directions for any family whose
    members meet the old graph. No claim for all-new paths; the empty
    family itself is harmless because any new tag also has an old owner. -/
theorem common_iff_project_common (r : V → V → Prop) (owner : W → V)
    (depth : W → Nat) (hr : ∀ a b, r a b → r b a)
    (ps : List (List (V ⊕ W)))
    (h : ∀ p∈ps, p.IsChain (adj r owner depth) ∧ ∃ a : V, Sum.inl a∈p) :
    (∃ z : V ⊕ W, ∀ p∈ps, z∈p) ↔
      (∃ a : V, ∀ p∈ps, a∈project p) := by
  constructor
  · rintro ⟨z,hz⟩
    cases z with
    | inl a => exact ⟨a,fun p hp => (project_mem p a).2 (hz p hp)⟩
    | inr w =>
      exact ⟨owner w,fun p hp =>
        owner_mem_project r owner depth hr p (h p hp).1 (h p hp).2 w (hz p hp)⟩
  · rintro ⟨a,ha⟩
    exact ⟨Sum.inl a,fun p hp => (project_mem p a).1 (ha p hp)⟩

/-- If a path attaining L+2t is supplied, any genuine globally longest
    simple expanded list projects to an old longest list.
    The attainment premise is essential; a single attachment alone
    need not achieve the two-arm upper bound. -/
theorem uniform_longest_projects (r : V → V → Prop) (owner : W → V)
    (depth : W → Nat) (t L : Nat)
    (hinj : ∀ u v, owner u=owner v → depth u=depth v → u=v)
    (hdepth : ∀ w, depth w<t)
    (hL : ∀ q : List V, q.Nodup → q.IsChain r → q.length-1≤L)
    (hLpos : 0<L)
    (hwitness : ∃ q : List (V ⊕ W), q.Nodup ∧ q.IsChain (adj r owner depth) ∧
      q.length-1=L+2*t)
    (p : List (V ⊕ W)) (hn : p.Nodup) (hc : p.IsChain (adj r owner depth))
    (hmax : ∀ q : List (V ⊕ W), q.Nodup → q.IsChain (adj r owner depth) →
      q.length-1≤p.length-1) :
    p.length-1=L+2*t ∧ (project p).Nodup ∧ (project p).IsChain r ∧
      (project p).length-1=L := by
  obtain ⟨q,hqN,hqC,hql⟩ := hwitness
  have hupper := uniform_upper r owner depth t L hinj hdepth hL p hn hc
  have hlower := hmax q hqN hqC
  have he : p.length-1=L+2*t := by omega
  have h := uniform_tie_projects r owner depth t L hinj hdepth hL hLpos p hn hc he
  exact ⟨he,h.1,h.2.1,h.2.2.1⟩

/-- Lower bounds on the number of empty-intersection witnesses transfer
    to expanded families at the sharp two-arm bound. The projected lists
    need not be distinct: the old common-point premise is stated for
    arbitrary lists of paths, including repetitions. -/
theorem uniform_ties_common (r : V → V → Prop) (owner : W → V)
    (depth : W → Nat) (t L k : Nat)
    (hinj : ∀ u v, owner u=owner v → depth u=depth v → u=v)
    (hdepth : ∀ w, depth w<t)
    (hL : ∀ q : List V, q.Nodup → q.IsChain r → q.length-1≤L)
    (hLpos : 0<L)
    (hcommon : ∀ qs : List (List V), qs.length≤k →
      (∀ q∈qs, q.Nodup ∧ q.IsChain r ∧ q.length-1=L) →
      ∃ a : V, ∀ q∈qs, a∈q)
    (ps : List (List (V ⊕ W))) (hcount : ps.length≤k)
    (hps : ∀ p∈ps, p.Nodup ∧ p.IsChain (adj r owner depth) ∧ p.length-1=L+2*t) :
    ∃ a : V, ∀ p∈ps, Sum.inl a∈p := by
  let qs := ps.map project
  have hqnum : qs.length≤k := by simpa [qs] using hcount
  have hq : ∀ q∈qs, q.Nodup ∧ q.IsChain r ∧ q.length-1=L := by
    intro q hmem
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hmem
    have h := hps p hp
    have hh := uniform_tie_projects r owner depth t L hinj hdepth hL hLpos
      p h.1 h.2.1 h.2.2
    exact ⟨hh.1,hh.2.1,hh.2.2.1⟩
  obtain ⟨a,ha⟩ := hcommon qs hqnum hq
  exact ⟨a,fun p hp =>
    (project_mem p a).1 (ha (project p) (List.mem_map.mpr ⟨p,hp,rfl⟩))⟩

end PendantExtension
