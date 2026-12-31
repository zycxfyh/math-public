/- Uncompiled. Local sufficient condition for literal permutation-cycle counts.
   Independent scoped refinement of Ádám's tournament arc reversal question. -/
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Data.Set.Card

namespace FCAdamLocal
open Equiv Equiv.Perm
variable {V : Type*} [DecidableEq V]

def rev (A : V → V → Prop) (u v : V) (x y : V) : Prop :=
  (A x y ∧ ¬ (x=u ∧ y=v)) ∨ (x=v ∧ y=u)

def cycles (A : V → V → Prop) : Set (Perm V) :=
  {p | p.IsCycle ∧ ∀ x, p x ≠ x → A x (p x)}

noncomputable def numCycles (A : V → V → Prop) : ℕ := (cycles A).ncard

def twist (u v : V) (p : Perm V) : Perm V :=
  swap u v * p * (swap u v)⁻¹

theorem twist_at (u v : V) (p : Perm V) (x : V) :
    twist u v p (swap u v x) = swap u v (p x) := by
  simp [twist,Equiv.Perm.mul_apply]

theorem twist_injective (u v : V) : Function.Injective (twist u v) := by
  intro p q h
  ext x
  apply (swap u v).injective
  rw [← twist_at, h,twist_at]

theorem rev_no_forward (A : V → V → Prop) {u v : V} (hne : u≠v) :
    ¬ rev A u v u v := by simp [rev,hne]

theorem rev_old {A : V → V → Prop} {u v x y : V}
    (h : rev A u v x y) (hnot : ¬ (x=v ∧ y=u)) : A x y :=
  (h.resolve_right hnot).1

theorem keep_old {A : V → V → Prop} {u v : V} {p : Perm V}
    (hp : p ∈ cycles (rev A u v)) (h : p v ≠ u) :
    p ∈ cycles A := by
  refine ⟨hp.1,fun x hx => rev_old (hp.2 x hx) ?_⟩
  rintro ⟨rfl,he⟩
  exact h he

theorem no_forward_in_rev {A : V → V → Prop} {u v : V}
    (hne : u≠v) {p : Perm V} (hp : p ∈ cycles (rev A u v)) :
    p u ≠ v := by
  intro he
  have hm : p u≠u := by rw [he]; exact hne.symm
  have ha := hp.2 u hm
  rw [he] at ha
  exact rev_no_forward A hne ha

theorem twist_forward {u v : V} {p : Perm V}
    (h : p v=u) : twist u v p u=v := by
  have ht := twist_at u v p v
  simpa [h] using ht

theorem swap_edge {A : V → V → Prop} {u v : V} (hne : u≠v)
    (huv : A u v)
    (hout : ∀ w, w≠u → w≠v → A u w → A v w)
    (hin : ∀ w, w≠u → w≠v → A w v → A w u)
    {p : Perm V} (hp : p ∈ cycles (rev A u v)) (h : p v=u)
    (x : V) (hm : p x≠x) :
    A (swap u v x) (swap u v (p x)) := by
  by_cases hxv : x=v
  · subst x
    simpa [h] using huv
  have hpnu : p x≠u := fun e => hxv (p.injective (e.trans h.symm))
  have hold := rev_old (hp.2 x hm) (fun hc => hxv hc.1)
  by_cases hxu : x=u
  · subst x
    have hpnv := no_forward_in_rev hne hp
    have h1 := hout (p u) hpnu hpnv hold
    simpa [Equiv.swap_apply_def,hpnu,hpnv] using h1
  · by_cases hpv : p x=v
    · have h1 := hin x hxu hxv (hpv ▸ hold)
      simpa [Equiv.swap_apply_def,hxu,hxv,hpv,hne,hne.symm] using h1
    · simpa [Equiv.swap_apply_def,hxu,hxv,hpnu,hpv] using hold

theorem twist_valid {A : V → V → Prop} {u v : V} (hne : u≠v)
    (huv : A u v)
    (hout : ∀ w, w≠u → w≠v → A u w → A v w)
    (hin : ∀ w, w≠u → w≠v → A w v → A w u)
    {p : Perm V} (hp : p ∈ cycles (rev A u v)) (h : p v=u) :
    twist u v p ∈ cycles A := by
  refine ⟨hp.1.conj,?_⟩
  intro x hx
  obtain ⟨y,rfl⟩ := (swap u v).surjective x
  rw [twist_at] at hx ⊢
  exact swap_edge hne huv hout hin hp h y
    (fun he => hx (congrArg (swap u v) he))

noncomputable def move (u v : V) (p : Perm V) : Perm V :=
  if p v=u then twist u v p else p

theorem move_valid {A : V → V → Prop} {u v : V} (hne : u≠v)
    (huv : A u v)
    (hout : ∀ w, w≠u → w≠v → A u w → A v w)
    (hin : ∀ w, w≠u → w≠v → A w v → A w u)
    {p : Perm V} (hp : p ∈ cycles (rev A u v)) :
    move u v p ∈ cycles A := by
  by_cases h : p v=u
  · simpa [move,h] using twist_valid hne huv hout hin hp h
  · simpa [move,h] using keep_old hp h

theorem move_injOn {A : V → V → Prop} {u v : V} (hne : u≠v) :
    Set.InjOn (move u v) (cycles (rev A u v)) := by
  intro p hp q hq he
  by_cases h1 : p v=u <;> by_cases h2 : q v=u
  · simp only [move,if_pos h1,if_pos h2] at he
    exact twist_injective u v he
  · simp only [move,if_pos h1,if_neg h2] at he
    have hv := twist_forward h1
    rw [he] at hv
    exact False.elim (no_forward_in_rev hne hq hv)
  · simp only [move,if_neg h1,if_pos h2] at he
    have hv := twist_forward h2
    rw [← he] at hv
    exact False.elim (no_forward_in_rev hne hp hv)
  · simpa [move,h1,h2] using he

-- An existing cycle permutation containing u→v→w, with u↛w,
-- is an explicit omitted image witness; no finite cycle search is needed.
theorem omitted {A : V → V → Prop} {u v w : V}
    (hne : u≠v) (hwu : w≠u) (hwv : w≠v) (hnuw : ¬ A u w)
    {t : Perm V} (ht1 : t u=v) (ht2 : t v=w) :
    t ∉ (move u v) '' cycles (rev A u v) := by
  rintro ⟨p,hp,he⟩
  by_cases h : p v=u
  · simp only [move,if_pos h] at he
    have hval := twist_at u v p u
    rw [he,swap_apply_left,ht2] at hval
    have hw : swap u v w = w := by simp [Equiv.swap_apply_def,hwu,hwv]
    have hpu : p u=w := (swap u v).injective (hval.symm.trans hw.symm)
    have hm : p u≠u := by rw [hpu]; exact hwu
    have ha := hp.2 u hm
    rw [hpu] at ha
    exact hnuw (rev_old ha (fun hc => hne hc.1))
  · simp only [move,if_neg h] at he
    exact no_forward_in_rev hne hp (he.symm ▸ ht1)

end FCAdamLocal
