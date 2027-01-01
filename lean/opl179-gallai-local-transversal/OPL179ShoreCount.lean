import OPL179PathEdits
import Init.Data.List.Count
import Mathlib.Data.Finset.Card

namespace OPL179

variable {V : Type*}

def headSlack (f : V → Bool) : List V → Nat
  | [] => 0
  | a::_ => if f a then 0 else 1

/-- At least one vertex of each consecutive pair belongs to the shore. -/
theorem shore_upper (f : V → Bool) :
    ∀ l : List V, l.IsChain (fun a b => f a ∨ f b) →
      l.length ≤ 2 * l.countP f + headSlack f l
  | [], _ => by simp [headSlack]
  | [a], _ => by cases h : f a <;> simp [headSlack,List.countP_cons,h]
  | a::b::r, h => by
    have hpair := List.isChain_cons_cons.mp h
    have ht := shore_upper f (b::r) hpair.2
    cases ha : f a <;> cases hb : f b <;>
      simp_all [headSlack,List.countP_cons] <;> omega

/-- No consecutive shore vertices, and the final vertex is outside. -/
theorem shore_lower (f : V → Bool) :
    ∀ l : List V, l.IsChain (fun a b => ¬(f a ∧ f b)) →
      (∀ x ∈ l.getLast?, ¬f x) →
      2 * l.countP f + headSlack f l ≤ l.length
  | [], _, _ => by simp [headSlack]
  | [a], _, hl => by
    have ha : ¬f a := hl a (by simp)
    simp [headSlack,List.countP_cons,ha]
  | a::b::r, h, hl => by
    have hpair := List.isChain_cons_cons.mp h
    have hl' : ∀ x ∈ (b::r).getLast?, ¬f x := by
      simpa only [List.getLast?_cons_cons] using hl
    have ht := shore_lower f (b::r) hpair.2 hl'
    cases ha : f a <;> cases hb : f b <;>
      simp_all [headSlack,List.countP_cons] <;> omega

theorem filter_card [DecidableEq V] (f : V → Bool)
    {l : List V} (hl : l.Nodup) :
    (l.filter f).toFinset.card = l.countP f := by
  rw [List.toFinset_card_of_nodup (hl.filter f),List.countP_eq_length_filter]

variable (G : SimpleGraph V)

theorem coSimplicial_dichotomy (u : V) (hne : ∃ v, G.Adj u v)
    (hanti : CoSimplicial G u) :
    GallaiVertex G u ∨ ∀ v, G.Adj u v → GallaiVertex G v := by
  classical
  by_cases hu : GallaiVertex G u
  · exact Or.inl hu
  right
  change ¬(∀ p, Longest G p → u ∈ p) at hu
  obtain ⟨p,hp'⟩ := not_forall.mp hu
  have hp : Longest G p := by
    by_contra h
    exact hp' (fun h' => False.elim (h h'))
  have hup : u ∉ p := fun h => hp' (fun _ => h)
  have hcover : ∀ v, G.Adj u v → v ∈ p :=
    fun v hv => omitted_neighbor_in_path G hp hup hanti v hv
  let f : V → Bool := fun x => decide (G.Adj u x)
  have hpc : p.IsChain (fun a b => ¬(f a ∧ f b)) := by
    apply List.isChain_iff_forall_rel_of_append_cons_cons.mpr
    intro a b l r he
    subst p
    simpa [f] using omit_pair G hp hup
  have hlast : ∀ x ∈ p.getLast?, ¬f x := by
    intro x hx
    simpa [f] using omit_last G hp hup x hx
  have hhead : headSlack f p = 1 := by
    cases p with
    | nil => exact (hp.1.1 rfl).elim
    | cons a r => simp [headSlack,f,omit_head G hp hup]
  have hlower := shore_lower f p hpc hlast
  rw [hhead] at hlower
  intro v hv q hq
  have hqc : q.IsChain (fun a b => f a ∨ f b) := by
    apply hq.1.2.2.imp
    intro a b hab
    by_contra h
    have ha : ¬G.Adj u a := fun ha => h (Or.inl (by simpa [f] using ha))
    have hb : ¬G.Adj u b := fun hb => h (Or.inr (by simpa [f] using hb))
    exact (hanti a b ha hb) hab
  have hupper := shore_upper f q hqc
  have hslack : headSlack f q ≤ 1 := by
    cases q with
    | nil => simp [headSlack]
    | cons a r => cases h : f a <;> simp [headSlack,h]
  have hlen : p.length = q.length :=
    Nat.le_antisymm (hq.2 p hp.1) (hp.2 q hq.1)
  have hcount : p.countP f ≤ q.countP f := by omega
  have hsub : (q.filter f).toFinset ⊆ (p.filter f).toFinset := by
    intro x hx
    have hx' := List.mem_filter.mp (List.mem_toFinset.mp hx)
    exact List.mem_toFinset.mpr (List.mem_filter.mpr
      ⟨hcover x (by simpa [f] using hx'.2),hx'.2⟩)
  have hcard : (p.filter f).toFinset.card ≤ (q.filter f).toFinset.card := by
    rw [filter_card f hp.1.2.1,filter_card f hq.1.2.1]
    exact hcount
  have he := Finset.eq_of_subset_of_card_le hsub hcard
  have hm : v ∈ (p.filter f).toFinset :=
    List.mem_toFinset.mpr (List.mem_filter.mpr
      ⟨hcover v hv,by simpa [f] using hv⟩)
  rw [← he] at hm
  exact (List.mem_filter.mp (List.mem_toFinset.mp hm)).1

theorem coSimplicial_gallai (u : V) (hne : ∃ v, G.Adj u v)
    (hanti : CoSimplicial G u) : ∃ v, GallaiVertex G v := by
  rcases coSimplicial_dichotomy G u hne hanti with h|h
  · exact ⟨u,h⟩
  · obtain ⟨v,hv⟩ := hne
    exact ⟨v,h v hv⟩

end OPL179
