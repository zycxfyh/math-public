import MatchChecker
import Mathlib.Data.List.Permutation
import Mathlib.Data.List.FinRange
namespace MatchingCount
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem inj_complete {m : Nat} {p : List (Key m)} (h : Function.Injective (posAt p)) : injCheck p = true := by
  apply List.all_eq_true.mpr
  intro a ha
  apply List.all_eq_true.mpr
  intro b hb
  by_cases he : posAt p a = posAt p b
  · simp [he,h he]
  · simp [he]

theorem legal_complete {m : Nat} {k : Key m} {ann : Option Nat} {p : List (Key m)}
    (h : Legal k ann (posAt p)) : legalCheck k ann p = true := by
  simp only [legalCheck,Bool.and_eq_true]
  refine ⟨inj_complete h.1,?_⟩
  cases ann with
  | none => rfl
  | some r => exact decide_eq_true_eq.mpr h.2

def orderRows (m : Nat) : List (List (Key m)) := (allKeys m).permutations'
theorem orders_cover {m : Nat} (p : Order m) (hi : Function.Injective p) : List.ofFn p ∈ orderRows m := by
  apply List.mem_permutations'.mpr
  have hs : Function.Surjective p := Finite.surjective_of_injective hi
  have hnodup := List.nodup_ofFn_ofInjective hi
  have hnodup' : (allKeys m).Nodup := List.nodup_finRange (2*m)
  apply List.perm_iff_count.mpr
  intro x
  obtain ⟨i,hi'⟩ := hs x
  have hx : x ∈ List.ofFn p := List.mem_ofFn.mpr ⟨i,hi'⟩
  rw [List.count_eq_one_of_mem hnodup hx,List.count_eq_one_of_mem hnodup' (mem_keys x)]

theorem pos_ofFn {m : Nat} (p : Order m) : posAt (List.ofFn p) = p := by
  funext x
  simp [posAt]

def upperCheck {m : Nat} (k : Key m) (ann : Option Nat) (t : Tree m) : Bool :=
  (orderRows m).all fun p => !legalCheck k ann p || decide (posAt p (eval (posAt p) t) = k)

theorem upper_sound {m : Nat} {k : Key m} {ann : Option Nat} {t : Tree m}
    (h : upperCheck k ann t = true) : Correct k ann [] t := by
  intro p hp _
  have hp' : Legal k ann (posAt (List.ofFn p)) := by simpa [pos_ofFn] using hp
  have hh := List.all_eq_true.mp h (List.ofFn p) (orders_cover p hp.1)
  simp [legal_complete hp',pos_ofFn] at hh
  exact hh

def Exact {m : Nat} (k : Key m) (ann : Option Nat) (d : Nat) : Prop :=
  (∃ t : Tree m, height t ≤ d ∧ Correct k ann [] t) ∧
    ∀ t : Tree m, height t < d → ¬ Correct k ann [] t

theorem exact_certified {m : Nat} {k : Key m} {ann : Option Nat} {d : Nat}
    (rs : Nat → Row m) (N i : Nat) (t : Tree m)
    (hall : ∀ j < N, checkRow k ann rs j = true) (hi : i < N)
    (hcs : (rowAt rs i).cs = []) (hd : (rowAt rs i).d+1=d)
    (hu : upperCheck k ann t = true) (ht : height t ≤ d) : Exact k ann d := by
  refine ⟨⟨t,ht,upper_sound hu⟩,?_⟩
  intro tr htr
  have hl := all_sound hall i hi
  rw [hcs] at hl
  exact hl tr (by omega)

theorem pair_count_first_zero {m : Nat} (p : Order m) (k : Key m)
    (hk : k.val = 0) (hi : Function.Injective p) : pairCount p k = 0 := by
  have he : (Finset.univ.filter fun j : Fin m => p (left j) ≤ k ∧ p (right j) ≤ k) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro j hj
    have h := (Finset.mem_filter.mp hj).2
    have h1 : p (left j) = k := by apply Fin.ext; have := h.1; change (p (left j)).val ≤ k.val at this; omega
    have h2 : p (right j) = k := by apply Fin.ext; have := h.2; change (p (right j)).val ≤ k.val at this; omega
    exact pair_distinct j (hi (h1.trans h2.symm))
  simp [pairCount,he]

theorem exact_first_match {m : Nat} {k : Key m} {d : Nat} (hk : k.val = 0)
    (h : Exact k none d) : Exact k (some 0) d := by
  have he (p : Order m) : Legal k none p ↔ Legal k (some 0) p := by
    constructor
    · intro hp
      exact ⟨hp.1,pair_count_first_zero p k hk hp.1⟩
    · intro hp
      exact ⟨hp.1,trivial⟩
  have hc (t : Tree m) : Correct k none [] t ↔ Correct k (some 0) [] t := by
    constructor <;> intro ht p hp hcs
    · exact ht p ((he p).mpr hp) hcs
    · exact ht p ((he p).mp hp) hcs
  exact ⟨by obtain ⟨t,ht,hc'⟩ := h.1; exact ⟨t,ht,(hc t).mp hc'⟩,
    fun t ht hc' => h.2 t ht ((hc t).mpr hc')⟩
end MatchingCount




