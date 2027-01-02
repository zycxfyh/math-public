import Mathlib.Data.List.Chain
import Mathlib.Data.List.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Option
import Mathlib.Logic.Equiv.Basic

namespace Q810.Counterexample.CoverWord
abbrev EdgeLabel := Fin 25

def ValidWord (L : Nat) (w : List EdgeLabel) : Prop :=
  w.length ≤ L ∧ w.IsChain (fun x y => x ≠ y)

abbrev Word (L : Nat) := {w : List EdgeLabel // ValidWord L w}

def stepList (L : Nat) (w : List EdgeLabel) (g : EdgeLabel) : List EdgeLabel :=
  if w.head? = some g then w.tail
  else if w.length < L then g :: w else w

theorem word_finite (L : Nat) : Finite (Word L) := by
  let enc (w : Word L) (i : Fin L) := w.val[i.val]?
  apply Finite.of_injective enc
  intro a b hab
  apply Subtype.ext
  apply List.ext_getElem?'
  intro n hn
  have hL : n < L := lt_of_lt_of_le hn (max_le a.property.1 b.property.1)
  exact congrFun hab ⟨n,hL⟩

instance (L : Nat) : Finite (Word L) := word_finite L
noncomputable instance (L : Nat) : Fintype (Word L) := Fintype.ofFinite _

def empty (L : Nat) : Word L := ⟨[], by simp [ValidWord, List.isChain_nil]⟩

theorem step_closed (L : Nat) (g : EdgeLabel) (w : Word L) :
    ValidWord L (stepList L w.val g) := by
  obtain ⟨w,hlen,hchain⟩ := w
  change w.length ≤ L at hlen
  change w.IsChain (fun x y => x ≠ y) at hchain
  change ValidWord L (stepList L w g)
  unfold stepList
  split
  · refine ⟨?_, hchain.tail⟩
    cases w with
    | nil => simp
    | cons a t =>
      simp only [List.tail_cons]
      simp only [List.length_cons] at hlen
      omega
  · rename_i hhead
    split
    · rename_i hlen'
      refine ⟨by simp only [List.length_cons]; omega, List.isChain_cons.mpr ⟨?_,hchain⟩⟩
      intro y hy he
      subst y
      have hh : w.head? = some g := by
        cases hw : w.head? <;> simp_all
      exact hhead hh
    · exact ⟨hlen,hchain⟩

theorem step_inverse (L : Nat) (g : EdgeLabel) (w : Word L) :
    stepList L (stepList L w.val g) g = w.val := by
  obtain ⟨w,hlen,hchain⟩ := w
  cases w with
  | nil =>
    by_cases h : 0 < L
    · simp [stepList,h]
    · simp [stepList,h]
  | cons a t =>
    by_cases h : a = g
    · subst a
      have ht : t.length < L := by simp only [List.length_cons] at hlen; omega
      have hh : t.head? ≠ some g := by
        intro he
        have hm : g ∈ t.head? := by simp [he]
        exact (List.isChain_cons.mp hchain).1 g hm rfl
      simp [stepList,hh,ht]
    · by_cases hr : t.length + 1 < L
      · simp [stepList,h,hr]
      · simp [stepList,h,hr]

def step (L : Nat) (g : EdgeLabel) (w : Word L) : Word L :=
  ⟨stepList L w.val g, step_closed L g w⟩

theorem step_involutive (L : Nat) (g : EdgeLabel) :
    Function.Involutive (step L g) := by
  intro w
  apply Subtype.ext
  exact step_inverse L g w

def sigma (L : Nat) (g : EdgeLabel) : Equiv.Perm (Word L) :=
  (step_involutive L g).toPerm (step L g)

@[simp] theorem sigma_val (L : Nat) (g : EdgeLabel) (w : Word L) :
    (sigma L g w).val = stepList L w.val g := rfl

@[simp] theorem sigma_twice (L : Nat) (g : EdgeLabel) (w : Word L) :
    sigma L g (sigma L g w) = w := step_involutive L g w

theorem fold_word (L : Nat) (w : List EdgeLabel) (hw : ValidWord L w) :
    w.foldl (stepList L) [] = w.reverse := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton t g ih =>
    obtain ⟨hlen,hchain⟩ := hw
    have hc := List.isChain_append.mp hchain
    have ht : t.length < L := by simp at hlen; omega
    have hvalid : ValidWord L t := ⟨ht.le,hc.1⟩
    have hh : t.reverse.head? ≠ some g := by
      intro he
      have hl : t.getLast? = some g := by simpa using he
      exact hc.2.2 g (by simp [hl]) g (by simp) rfl
    have hr : t.reverse.length < L := by simpa using ht
    rw [List.foldl_append,ih hvalid]
    have hh' : t.getLast? ≠ some g := by simpa using hh
    simp [stepList,hh',ht]

end Q810.Counterexample.CoverWord
