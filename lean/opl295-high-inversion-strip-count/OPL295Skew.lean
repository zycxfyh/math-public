/- Static OPL295: descending-block composition, counting and avoidance.
   This is a reusable local step, not the global strip injection. -/
import OPL295Marker

open scoped List

namespace OPL295

def DescendingAcross (l r : List Nat) : Prop :=
  ∀ x ∈ l, ∀ y ∈ r, y < x

theorem noninv_descending_append (l r : List Nat)
    (h : DescendingAcross l r) :
    noninv (l ++ r) = noninv l + noninv r := by
  induction l with
  | nil => simp [noninv]
  | cons x xs ih =>
    have ht : DescendingAcross xs r := by
      intro a ha b hb
      exact h a (by simp [ha]) b hb
    have hz : r.filter (fun y => decide (x < y)) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro y hy
      have hh := h x (by simp) y hy
      have hn : ¬ x < y := by omega
      simp [hn]
    simp only [List.cons_append,noninv,List.filter_append,hz,List.append_nil,ih ht]
    omega

/-- Since the first element of 1324 is smallest and its last largest,
    no forbidden subsequence can cross a descending block boundary. -/
theorem avoid1324_descending_append (l r : List Nat)
    (h : DescendingAcross l r) (hl : Avoid1324 l) (hr : Avoid1324 r) :
    Avoid1324 (l ++ r) := by
  intro a b c d hac hcb hbd hs
  obtain ⟨p,q,he,hp,hq⟩ := List.sublist_append_iff.mp hs
  by_cases hp0 : p = []
  · subst p
    have he' : [a,b,c,d] = q := by simpa using he
    exact hr a b c d hac hcb hbd (he'.symm ▸ hq)
  by_cases hq0 : q = []
  · subst q
    have he' : [a,b,c,d] = p := by simpa using he
    exact hl a b c d hac hcb hbd (he'.symm ▸ hp)
  have hhead : p.head? = some a := by
    have hh := congrArg List.head? he
    rw [List.head?_append,List.head?_eq_some_head hp0] at hh
    have ha : a = p.head hp0 := by simpa using hh
    rw [List.head?_eq_some_head hp0,ha]
  have hlast : q.getLast? = some d := by
    have hh := congrArg List.getLast? he
    rw [List.getLast?_append,List.getLast?_eq_some_getLast hq0] at hh
    have hd : d = q.getLast hq0 := by simpa using hh
    rw [List.getLast?_eq_some_getLast hq0,hd]
  have hda := h a (hp.mem (List.mem_of_head? hhead)) d
    (hq.mem (List.mem_of_getLast? hlast))
  omega

theorem noninv_rev_block (l : List Nat)
    (h : ∀ x y : Nat, [x,y] <+ l → y < x) :
    noninv l = 0 := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    have htail : ∀ a b : Nat, [a,b] <+ xs → b < a := by
      intro a b hab
      exact h a b (hab.cons x)
    have hz : xs.filter (fun y => decide (x < y)) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro y hy
      have hs : [x,y] <+ x :: xs :=
        (List.singleton_sublist.mpr hy).cons_cons x
      have hh := h x y hs
      have hn : ¬ x < y := by omega
      simp [hn]
    rw [noninv,hz,ih htail]
    rfl

/-- Replacing any descending block by an equally ordered marker of N
    internal increasing pairs increases the total by exactly N.
    The rank permutation and existence of such a block are separate. -/
theorem replacement_noninv
    (p old new s : List Nat)
    (hp₀ : DescendingAcross p old)
    (hp₁ : DescendingAcross p new)
    (hps : DescendingAcross p s)
    (hs₀ : DescendingAcross old s)
    (hs₁ : DescendingAcross new s)
    (hOld : noninv old = 0) (N : Nat) (hNew : noninv new = N) :
    noninv (p ++ new ++ s) = noninv (p ++ old ++ s) + N := by
  have hcast₀ : DescendingAcross (p ++ old) s := by
    intro x hx y hy
    rcases List.mem_append.mp hx with hx | hx
    · exact hps x hx y hy
    · exact hs₀ x hx y hy
  have hcast₁ : DescendingAcross (p ++ new) s := by
    intro x hx y hy
    rcases List.mem_append.mp hx with hx | hx
    · exact hps x hx y hy
    · exact hs₁ x hx y hy
  rw [noninv_descending_append _ _ hcast₁,
      noninv_descending_append _ _ hcast₀,
      noninv_descending_append _ _ hp₁,
      noninv_descending_append _ _ hp₀,hOld,hNew]
  omega

end OPL295
