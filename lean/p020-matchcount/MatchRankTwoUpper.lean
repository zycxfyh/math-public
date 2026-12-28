import MatchRankTwoPromise
namespace MatchingCount
namespace RankTwo

def finish {m : Nat} (j : Fin m) : Tree m :=
  .ask (left j) (right j) (.leaf (right j)) (.leaf (left j))

def scanTree {m : Nat} (curr : Fin m) : List (Fin m) → Tree m
  | [] => finish curr
  | next::rest => .ask (left curr) (left next) (scanTree curr rest) (scanTree next rest)

def scanWinner {m : Nat} (p : Order m) (curr : Fin m) : List (Fin m) → Fin m
  | [] => curr
  | next::rest => if p (left curr) < p (left next) then scanWinner p curr rest else scanWinner p next rest

theorem scan_height {m : Nat} (curr : Fin m) (rest : List (Fin m)) :
    height (scanTree curr rest) ≤ rest.length+1 := by
  induction rest generalizing curr with
  | nil => simp [scanTree,finish,height]
  | cons nxt tail ih =>
    have ha := ih curr
    have hb := ih nxt
    simp only [scanTree,height,List.length_cons]
    omega

theorem scan_eval {m : Nat} (p : Order m) (curr : Fin m) (rest : List (Fin m)) :
    eval p (scanTree curr rest) = eval p (finish (scanWinner p curr rest)) := by
  induction rest generalizing curr with
  | nil => rfl
  | cons nxt tail ih =>
    by_cases h : p (left curr) < p (left nxt) <;> simp [scanTree,scanWinner,eval,h,ih]

theorem scan_min {m : Nat} (p : Order m) (curr : Fin m) (rest : List (Fin m)) :
    ∀ j ∈ curr::rest, p (left (scanWinner p curr rest)) ≤ p (left j) := by
  induction rest generalizing curr with
  | nil => intro j hj; simp at hj; subst j; simp [scanWinner]
  | cons nxt tail ih =>
    intro j hj
    simp only [List.mem_cons] at hj
    by_cases h : p (left curr) < p (left nxt)
    · simp only [scanWinner,h,ite_true]
      rcases hj with he|he|hj
      · rw [he]; exact ih curr curr (by simp)
      · rw [he]; exact (ih curr curr (by simp)).trans (le_of_lt h)
      · exact ih curr j (by simp [hj])
    · simp only [scanWinner,h,ite_false]
      rcases hj with he|he|hj
      · rw [he]; exact (ih nxt nxt (by simp)).trans (le_of_not_gt h)
      · rw [he]; exact ih nxt nxt (by simp)
      · exact ih nxt j (by simp [hj])

noncomputable def restPairs {m : Nat} (hm : 0 < m) : List (Fin m) := (Finset.univ.erase (zeroPair hm)).toList

theorem rest_length {m : Nat} (hm : 0 < m) : (restPairs hm).length = m-1 := by
  simp [restPairs,Finset.card_erase_of_mem (Finset.mem_univ (zeroPair hm))]

theorem all_pairs_covered {m : Nat} (hm : 0 < m) (j : Fin m) : j ∈ zeroPair hm :: restPairs hm := by
  by_cases h : j=zeroPair hm <;> simp [restPairs,h]

theorem finish_correct {m : Nat} (hm : 0 < m) (p : Order m) (hi : Function.Injective p)
    (j : Fin m) (hl : p (left j) ≤ target hm) (hr : p (right j) ≤ target hm) :
    p (eval p (finish j)) = target hm := by
  have hne := two_positions_distinct p hi j
  by_cases h : p (left j) < p (right j)
  · simp only [finish,eval,h,ite_true]
    apply Fin.ext
    change (p (right j)).val = 1
    change (p (left j)).val ≤ 1 at hl
    change (p (right j)).val ≤ 1 at hr
    change (p (left j)).val < (p (right j)).val at h
    omega
  · simp only [finish,eval,h,ite_false]
    apply Fin.ext
    change (p (left j)).val = 1
    change (p (left j)).val ≤ 1 at hl
    change (p (right j)).val ≤ 1 at hr
    change ¬ (p (left j)).val < (p (right j)).val at h
    omega

theorem upper {m : Nat} (hm : 0 < m) :
    ∃ t : Tree m, height t ≤ m ∧ Correct (target hm) (some 1) [] t := by
  refine ⟨scanTree (zeroPair hm) (restPairs hm),?_,?_⟩
  · have h := scan_height (zeroPair hm) (restPairs hm)
    rw [rest_length] at h
    omega
  · intro p hp _
    obtain ⟨j,hl,hr⟩ := exists_top_pair hm p hp
    let winner := scanWinner p (zeroPair hm) (restPairs hm)
    have hw : p (left winner) ≤ p (left j) := scan_min p (zeroPair hm) (restPairs hm) j (all_pairs_covered hm j)
    have he : winner = j := by
      rcases small_key_in_pair hm p hp.1 j hl hr (left winner) (hw.trans hl) with h|h
      · simpa only [pairOf_left] using congrArg pairOf h
      · simpa only [pairOf_left,pairOf_right] using congrArg pairOf h
    rw [scan_eval]
    change p (eval p (finish winner)) = target hm
    rw [he]
    exact finish_correct hm p hp.1 j hl hr
end RankTwo
end MatchingCount
