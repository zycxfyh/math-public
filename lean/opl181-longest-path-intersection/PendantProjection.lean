import Mathlib.Data.List.Chain
import Mathlib.Data.List.Nodup

namespace PendantExtension

variable {V W : Type*}

/-- The old relation is unchanged. Every new tag has one owner and one
    coordinate; the only old/new edge is at coordinate zero. -/
def adj (r : V → V → Prop) (owner : W → V) (depth : W → Nat) :
    V ⊕ W → V ⊕ W → Prop
  | .inl a, .inl b => r a b
  | .inl a, .inr w => owner w = a ∧ depth w = 0
  | .inr w, .inl a => owner w = a ∧ depth w = 0
  | .inr u, .inr w => owner u = owner w ∧
      (depth w = depth u+1 ∨ depth u = depth w+1)

theorem adj_symm (r : V → V → Prop) (owner : W → V) (depth : W → Nat)
    (hr : ∀ a b, r a b → r b a) :
    ∀ a b, adj r owner depth a b → adj r owner depth b a := by
  intro a b h
  cases a with
  | inl a =>
    cases b with
    | inl b => exact hr a b h
    | inr w => exact h
  | inr u =>
    cases b with
    | inl a => exact h
    | inr w =>
      change owner u = owner w ∧
        (depth w = depth u+1 ∨ depth u = depth w+1) at h
      exact ⟨h.1.symm,h.2.elim Or.inr Or.inl⟩

def NoOld (p : List (V ⊕ W)) : Prop := ∀ a : V, Sum.inl a ∉ p

def oldTag : V ⊕ W → Option V
  | .inl a => some a
  | .inr _ => none

def project (p : List (V ⊕ W)) : List V := p.filterMap oldTag

theorem noOld_nil : NoOld ([] : List (V ⊕ W)) := by
  intro v; simp

theorem noOld_cons_new (w : W) (p : List (V ⊕ W)) (h : NoOld p) :
    NoOld (Sum.inr w :: p) := by
  intro v hv
  exact h v (by simpa using hv)

theorem noOld_tail {x : V ⊕ W} {p : List (V ⊕ W)}
    (h : NoOld (x::p)) : NoOld p := by
  intro a ha
  exact h a (List.mem_cons_of_mem _ ha)

theorem project_mem (p : List (V ⊕ W)) (a : V) :
    a ∈ project p ↔ Sum.inl a ∈ p := by
  induction p with
  | nil => simp [project]
  | cons x xs ih =>
    cases x with
    | inl v =>
      change (a ∈ v::project xs) ↔ Sum.inl a ∈ Sum.inl v::xs
      simp [ih]
    | inr w =>
      change (a ∈ project xs) ↔ Sum.inl a ∈ Sum.inr w::xs
      simpa [ih]

theorem noOld_project_iff (p : List (V ⊕ W)) : NoOld p ↔ project p=[] := by
  constructor
  · intro h
    apply List.filterMap_eq_nil_iff.mpr
    intro x hx
    cases x with
    | inl a => exact False.elim (h a hx)
    | inr w => rfl
  · intro h a ha
    have hm := (project_mem p a).2 ha
    rw [h] at hm
    simp at hm

theorem project_append (p q : List (V ⊕ W)) :
    project (p++q)=project p++project q := by simp [project]

theorem project_map_old (p : List V) :
    project (p.map (Sum.inl : V → V ⊕ W))=p := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    change a :: project (p.map (Sum.inl : V → V ⊕ W))=a::p
    rw [ih]

/-- If a chain beginning at a new tag ever reaches an old vertex,
    the first old vertex is its owner. No simplicity hypothesis needed. -/
theorem first_old_owner (r : V → V → Prop) (owner : W → V)
    (depth : W → Nat) : ∀ (q : List (V ⊕ W)) (w : W),
    (Sum.inr w::q).IsChain (adj r owner depth) →
    (∃ a : V, Sum.inl a∈q) →
    ∃ a : V, Sum.inl a∈q ∧ a=owner w := by
  intro q
  induction q with
  | nil => intro w hc h; simp at h
  | cons x xs ih =>
    intro w hc h
    have hpair := List.isChain_cons_cons.mp hc
    cases x with
    | inl a =>
      have he : owner w=a ∧ depth w=0 := hpair.1
      exact ⟨a,by simp,he.1.symm⟩
    | inr u =>
      have he : owner w=owner u ∧
          (depth u=depth w+1 ∨ depth w=depth u+1) := hpair.1
      have hex : ∃ a : V, Sum.inl a∈xs := by
        obtain ⟨a,ha⟩ := h
        exact ⟨a,by simpa using ha⟩
      obtain ⟨a,ha,hae⟩ := ih u hpair.2 hex
      exact ⟨a,List.mem_cons_of_mem _ ha,hae.trans he.1.symm⟩

/-- After leaving an old vertex for its pendant arm, a simple path
    never meets another old vertex: returning would repeat the owner. -/
theorem no_old_after_new (r : V → V → Prop) (owner : W → V)
    (depth : W → Nat) (a : V) (w : W) (q : List (V ⊕ W))
    (hn : (Sum.inl a::Sum.inr w::q).Nodup)
    (hc : (Sum.inl a::Sum.inr w::q).IsChain (adj r owner depth)) :
    NoOld (Sum.inr w::q) := by
  intro v hv
  have hvq : Sum.inl v∈q := by simpa using hv
  have hpair := List.isChain_cons_cons.mp hc
  have he : owner w=a ∧ depth w=0 := hpair.1
  obtain ⟨b,hb,hbe⟩ := first_old_owner r owner depth q w hpair.2 ⟨v,hvq⟩
  have hba : b=a := hbe.trans he.1
  have hbq : Sum.inl a∈q := by simpa [hba] using hb
  exact (List.nodup_cons.mp hn).1 (List.mem_cons_of_mem _ hbq)

theorem split_from_old (r : V → V → Prop) (owner : W → V)
    (depth : W → Nat) : ∀ (q : List (V ⊕ W)) (a : V),
    (Sum.inl a::q).Nodup →
    (Sum.inl a::q).IsChain (adj r owner depth) →
    ∃ mid : List V, ∃ post : List (V ⊕ W),
      q=mid.map Sum.inl++post ∧ NoOld post := by
  intro q
  induction q with
  | nil =>
    intro a hn hc
    exact ⟨[],[],rfl,noOld_nil⟩
  | cons x xs ih =>
    intro a hn hc
    cases x with
    | inl b =>
      obtain ⟨mid,post,he,hpost⟩ := ih b
        (List.nodup_cons.mp hn).2 (List.isChain_cons_cons.mp hc).2
      exact ⟨b::mid,post,by simp [he],hpost⟩
    | inr w =>
      exact ⟨[],Sum.inr w::xs,rfl,no_old_after_new r owner depth a w xs hn hc⟩

/-- Every simple expanded list has one contiguous old interval.
    Empty, all-new, one-old and multi-old paths are all included. -/
theorem split_old_interval (r : V → V → Prop) (owner : W → V)
    (depth : W → Nat) (p : List (V ⊕ W))
    (hn : p.Nodup) (hc : p.IsChain (adj r owner depth)) :
    ∃ pre : List (V ⊕ W), ∃ mid : List V, ∃ post : List (V ⊕ W),
      p=pre++mid.map Sum.inl++post ∧ NoOld pre ∧ NoOld post := by
  induction p with
  | nil => exact ⟨[],[],[],rfl,noOld_nil,noOld_nil⟩
  | cons x xs ih =>
    cases x with
    | inl a =>
      obtain ⟨mid,post,he,hpost⟩ := split_from_old r owner depth xs a hn hc
      exact ⟨[],a::mid,post,by simp [he],noOld_nil,hpost⟩
    | inr w =>
      have ht : xs.IsChain (adj r owner depth) := hc.tail
      obtain ⟨pre,mid,post,he,hpre,hpost⟩ := ih (List.nodup_cons.mp hn).2 ht
      exact ⟨Sum.inr w::pre,mid,post,by simp [he],noOld_cons_new w pre hpre,hpost⟩

theorem project_interval (pre post : List (V ⊕ W)) (mid : List V)
    (hp : NoOld pre) (hq : NoOld post) :
    project (pre++mid.map Sum.inl++post)=mid := by
  rw [project_append,project_append,(noOld_project_iff pre).mp hp,
    (noOld_project_iff post).mp hq,project_map_old]
  simp

theorem project_simple (r : V → V → Prop) (owner : W → V)
    (depth : W → Nat) (p : List (V ⊕ W))
    (hn : p.Nodup) (hc : p.IsChain (adj r owner depth)) :
    (project p).Nodup ∧ (project p).IsChain r := by
  obtain ⟨pre,mid,post,he,hp,hq⟩ := split_old_interval r owner depth p hn hc
  have hproj : project p=mid := by rw [he]; exact project_interval pre post mid hp hq
  rw [he] at hn hc
  rw [hproj]
  have hmN : (mid.map (Sum.inl : V → V ⊕ W)).Nodup :=
    hn.of_append_left.of_append_right
  have hmC : (mid.map (Sum.inl : V → V ⊕ W)).IsChain (adj r owner depth) :=
    hc.left_of_append.right_of_append
  exact ⟨List.Nodup.of_map Sum.inl hmN,
    List.isChain_of_isChain_map Sum.inl (fun _ _ h => h) hmC⟩

end PendantExtension
