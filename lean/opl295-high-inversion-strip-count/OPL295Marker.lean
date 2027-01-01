/- Static OPL295: exact high-inversion marker construction, pure Init.
   Lists permuting the literal zero-based range represent permutations. -/
import Init.Data.List.Perm
import Init.Data.List.Range
import Init.Data.List.Sublist
import Init.Omega

open scoped List

namespace OPL295

def noninv : List Nat → Nat
  | [] => 0
  | x :: xs => (xs.filter (fun y => decide (x < y))).length + noninv xs

def tri : Nat → Nat
  | 0 => 0
  | n+1 => tri n + n

def Avoid213 (l : List Nat) : Prop :=
  ∀ a b c : Nat, b < a → a < c → ¬ [a,b,c] <+ l

def Avoid1324 (l : List Nat) : Prop :=
  ∀ a b c d : Nat, a < c → c < b → b < d → ¬ [a,b,c,d] <+ l

def shift (l : List Nat) := l.map Nat.succ

def prependMin (l : List Nat) := 0 :: shift l

def appendMin (l : List Nat) := shift l ++ [0]

theorem avoids1324_of_avoid213 {l : List Nat} (h : Avoid213 l) :
    Avoid1324 l := by
  intro a b c d _ hcb hbd hs
  exact h b c d hcb hbd (List.sublist_of_cons_sublist hs)

theorem avoid213_shift {l : List Nat} (h : Avoid213 l) :
    Avoid213 (shift l) := by
  intro a b c hba hac hs
  have hb : b > 0 := by
    have hm : b ∈ shift l := hs.mem (by simp)
    obtain ⟨x,_,he⟩ := List.mem_map.mp hm
    omega
  have hm : [a.pred,b.pred,c.pred] <+ l := by
    simpa [shift,List.map_map,Function.comp_def] using hs.map Nat.pred
  exact h a.pred b.pred c.pred (Nat.pred_lt_pred (by omega) hba) (Nat.pred_lt_pred (by omega) hac) hm

theorem avoid213_cons_zero {l : List Nat} (h : Avoid213 l) :
    Avoid213 (0 :: l) := by
  intro a b c hba hac hs
  rcases List.sublist_cons_iff.mp hs with hs | ⟨t,he,ht⟩
  · exact h a b c hba hac hs
  · have ha : a = 0 := (List.cons.inj he).1
    omega

theorem avoid213_append_zero {l : List Nat} (h : Avoid213 l) :
    Avoid213 (l ++ [0]) := by
  intro a b c hba hac hs
  obtain ⟨p,q,he,hp,hq⟩ := List.sublist_append_iff.mp hs
  cases q with
  | nil =>
    have he' : [a,b,c] = p := by simpa using he
    exact h a b c hba hac (he'.symm ▸ hp)
  | cons d ds =>
    have hq' : d :: ds = [0] := hq.eq_of_length_le (by simp)
    rw [hq'] at he
    have hc : c = 0 := by
      have hh := congrArg List.getLast? he
      rw [List.getLast?_concat] at hh
      simpa using hh
    omega

theorem perm_prependMin {n : Nat} {l : List Nat}
    (h : List.Perm l (List.range n)) :
    List.Perm (prependMin l) (List.range (n+1)) := by
  rw [List.range_succ_eq_map]
  exact (h.map Nat.succ).cons 0

theorem perm_appendMin {n : Nat} {l : List Nat}
    (h : List.Perm l (List.range n)) :
    List.Perm (appendMin l) (List.range (n+1)) :=
  (List.perm_append_singleton 0 (shift l)).trans (perm_prependMin h)

theorem noninv_filter_shift (x : Nat) (l : List Nat) :
    ((shift l).filter (fun y => decide (Nat.succ x < y))).length =
    (l.filter (fun y => decide (x < y))).length := by
  induction l with
  | nil => rfl
  | cons y ys ih =>
    change ((Nat.succ y :: shift ys).filter (fun z => decide (Nat.succ x < z))).length =
      ((y :: ys).filter (fun z => decide (x < z))).length
    by_cases h : x < y <;>
      simp [List.filter_cons,Nat.succ_lt_succ_iff,h,ih]

theorem noninv_shift (l : List Nat) : noninv (shift l) = noninv l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    change ((shift xs).filter (fun y => decide (Nat.succ x < y))).length +
      noninv (shift xs) = (xs.filter (fun y => decide (x < y))).length + noninv xs
    rw [noninv_filter_shift,ih]

theorem noninv_append_zero (l : List Nat) : noninv (l ++ [0]) = noninv l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append,noninv,List.filter_append,List.length_append,ih]
    simp

theorem filter_shift_positive (l : List Nat) :
    ((shift l).filter (fun y => decide (0 < y))).length = l.length := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    change ((Nat.succ x :: shift xs).filter (fun y => decide (0 < y))).length =
      (x :: xs).length
    simp [List.filter_cons,ih]

theorem noninv_prependMin (l : List Nat) :
    noninv (prependMin l) = l.length + noninv l := by
  change ((shift l).filter (fun y => decide (0 < y))).length +
    noninv (shift l) = l.length + noninv l
  rw [filter_shift_positive,noninv_shift]

theorem noninv_appendMin (l : List Nat) :
    noninv (appendMin l) = noninv l := by
  unfold appendMin
  rw [noninv_append_zero,noninv_shift]

theorem tri_ge (n : Nat) : n ≤ tri n + 1 := by
  cases n <;> simp only [tri] <;> omega

/-- Every inversion deficit 0…tri n is attained by a permutation
    avoiding 213. Increasing pair counts are the deficits from reversal. -/
theorem exact_noninv_avoid213 (n q : Nat) (hq : q ≤ tri n) :
    ∃ l : List Nat, List.Perm l (List.range n) ∧ Avoid213 l ∧ noninv l = q := by
  induction n generalizing q with
  | zero =>
    have hq0 : q = 0 := by change q ≤ 0 at hq; omega
    refine ⟨[],List.Perm.refl _,?_,hq0.symm⟩
    intro a b c _ _ hs
    have hh := hs.length_le
    simp at hh
  | succ n ih =>
    change q ≤ tri n + n at hq
    by_cases hl : q ≤ tri n
    · obtain ⟨l,hp,ha,hn⟩ := ih q hl
      refine ⟨appendMin l,perm_appendMin hp,
        avoid213_append_zero (avoid213_shift ha),?_⟩
      rw [noninv_appendMin,hn]
    · have hge : n ≤ q := by have hh := tri_ge n; omega
      have hq' : q-n ≤ tri n := by omega
      obtain ⟨l,hp,ha,hn⟩ := ih (q-n) hq'
      refine ⟨prependMin l,perm_prependMin hp,
        avoid213_cons_zero (avoid213_shift ha),?_⟩
      have hlen : l.length = n := by simpa using hp.length_eq
      rw [noninv_prependMin,hlen,hn]
      omega

/-- A marker beginning with the minimum, of prescribed length and
    number of noninversions, whenever m−1 ≤ N ≤ tri m. -/
theorem marker_exists (m N : Nat) (hpos : 1 ≤ m)
    (hlo : m-1 ≤ N) (hhi : N ≤ tri m) :
    ∃ l : List Nat, List.Perm l (List.range m) ∧
      l.head? = some 0 ∧ Avoid1324 l ∧ noninv l = N := by
  cases m with
  | zero => omega
  | succ t =>
    change t ≤ N at hlo
    change N ≤ tri t + t at hhi
    obtain ⟨l,hp,ha,hn⟩ := exact_noninv_avoid213 t (N-t) (by omega)
    refine ⟨prependMin l,perm_prependMin hp,rfl,
      avoids1324_of_avoid213 (avoid213_cons_zero (avoid213_shift ha)),?_⟩
    have hlen : l.length = t := by simpa using hp.length_eq
    rw [noninv_prependMin,hlen,hn]
    omega

end OPL295
