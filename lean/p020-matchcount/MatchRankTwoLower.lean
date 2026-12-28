import MatchRankTwoMoves
import MatchRankTwoUpper
namespace MatchingCount
namespace RankTwo

def trace {m : Nat} (p : Order m) : Tree m → List (Constraint m)
  | .leaf _ => []
  | .ask a b y n => (a,b) :: if p a < p b then trace p y else trace p n

theorem trace_length {m : Nat} (p : Order m) (t : Tree m) : (trace p t).length = actualCost p t := by
  induction t with
  | leaf x => rfl
  | ask a b y n iy inn => by_cases h : p a < p b <;> simp [trace,actualCost,h,iy,inn] <;> omega

theorem trace_agreement {m : Nat} (p q : Order m) (t : Tree m)
    (h : ∀ c ∈ trace p t, (p c.1 < p c.2 ↔ q c.1 < q c.2)) : eval q t = eval p t := by
  induction t with
  | leaf x => rfl
  | ask a b y n iy inn =>
    by_cases hp : p a < p b
    · have hq := (h (a,b) (by simp [trace,hp])).mp hp
      simp only [eval,hp,hq,ite_true]
      exact iy (fun c hc => h c (by simp [trace,hp,hc]))
    · have hq : ¬ q a < q b := fun hq => hp ((h (a,b) (by simp [trace,hp])).mpr hq)
      simp only [eval,hp,hq,ite_false]
      exact inn (fun c hc => h c (by simp [trace,hp,hc]))

def lossPair {m : Nat} (c : Constraint m) : Option (Fin m) :=
  if pairOf c.1 = pairOf c.2 then none
  else if c.1 < c.2 then some (pairOf c.2) else some (pairOf c.1)

theorem move_agrees {m : Nat} (j : Fin m) (a b : Key m) (h : lossPair (a,b) ≠ some j) :
    a < b ↔ moveFront j a < moveFront j b := by
  by_cases hab : a < b
  · have hg : moveFront j a < moveFront j b := by
      by_contra hbad
      have hf := move_flip j a b hab hbad
      have hn : pairOf a ≠ j := fun he => hf.2 (he.trans hf.1.symm)
      exact h (by simp [lossPair,hf.1,hn,hab])
    simp [hab,hg]
  · by_cases hba : b < a
    · have hg : moveFront j b < moveFront j a := by
        by_contra hbad
        have hf := move_flip j b a hba hbad
        have hn : j ≠ pairOf b := fun he => hf.2 (he.symm.trans hf.1.symm)
        exact h (by simp [lossPair,hf.1,hn,hab])
      simp [hab,not_lt_of_ge (le_of_lt hg)]
    · have he : a=b := le_antisymm (le_of_not_gt hba) (le_of_not_gt hab)
      subst b
      simp

theorem swap_agrees {m : Nat} (hm : 0 < m) (a b : Key m) (h : lossPair (a,b) ≠ none) :
    a < b ↔ swapFirst hm a < swapFirst hm b := by
  by_cases hab : a < b
  · have hg : swapFirst hm a < swapFirst hm b := by
      by_contra hbad
      exact h (by simp [lossPair,swap_flip hm a b hab hbad])
    simp [hab,hg]
  · by_cases hba : b < a
    · have hg : swapFirst hm b < swapFirst hm a := by
        by_contra hbad
        exact h (by simp [lossPair,(swap_flip hm b a hba hbad).symm])
      simp [hab,not_lt_of_ge (le_of_lt hg)]
    · have he : a=b := le_antisymm (le_of_not_gt hba) (le_of_not_gt hab)
      subst b
      simp

theorem baseline_path_lower {m : Nat} (hm : 0 < m) (t : Tree m)
    (hc : Correct (target hm) (some 1) [] t) : m ≤ actualCost (id : Order m) t := by
  let path := trace (id : Order m) t
  let losses := path.filterMap lossPair
  have hout : eval (id : Order m) t = target hm := by
    exact hc (id : Order m) (baseline_legal hm) (by simp [Respects])
  have hcover : ∀ j : Fin m, j ≠ zeroPair hm → j ∈ losses := by
    intro j hj
    by_contra hmissing
    have he := trace_agreement (id : Order m) (moveFront j) t (by
      intro c hmem
      change c.1 < c.2 ↔ moveFront j c.1 < moveFront j c.2
      apply move_agrees
      intro he
      apply hmissing
      exact List.mem_filterMap.mpr ⟨c,hmem,he⟩)
    have hcorrect := hc (moveFront j) (move_legal hm j) (by simp [Respects])
    rw [he,hout] at hcorrect
    exact move_changes_answer hm j hj hcorrect
  have hnone : ∃ c ∈ path, lossPair c = none := by
    by_contra! hnone
    have he := trace_agreement (id : Order m) (swapFirst hm) t (by
      intro c hmem
      change c.1 < c.2 ↔ swapFirst hm c.1 < swapFirst hm c.2
      exact swap_agrees hm c.1 c.2 (hnone c hmem))
    have hcorrect := hc (swapFirst hm) (swap_legal hm) (by simp [Respects])
    rw [he,hout] at hcorrect
    exact swap_changes_answer hm hcorrect
  have hsub : Finset.univ.erase (zeroPair hm) ⊆ losses.toFinset := by
    intro j hj
    exact List.mem_toFinset.mpr (hcover j (Finset.mem_erase.mp hj).1)
  have hcard := Finset.card_le_card hsub
  have hlen := List.toFinset_card_le losses
  have huniv : (Finset.univ.erase (zeroPair hm)).card = m-1 := by simp [Finset.card_erase_of_mem (Finset.mem_univ (zeroPair hm))]
  rw [huniv] at hcard
  have hs : losses.length < path.length := by
    have hl : losses.length ≤ path.length := List.length_filterMap_le lossPair path
    by_contra hn
    have he : losses.length = path.length := by omega
    have hall := List.filterMap_length_eq_length.mp he
    obtain ⟨c,hc,hfail⟩ := hnone
    have hh := hall c hc
    simp [hfail] at hh
  have hpath : path.length = actualCost (id : Order m) t := trace_length _ _
  omega

theorem arbitrary_rank2_ann1 {m : Nat} (hm : 0 < m) : Exact (target hm) (some 1) m := by
  refine ⟨upper hm,?_⟩
  intro t ht hc
  have h := baseline_path_lower hm t hc
  have hh := actualCost_le_height (id : Order m) t
  omega

theorem arbitrary_rank2_ann1_actual {m : Nat} (hm : 0 < m) : PathExact (target hm) (some 1) m :=
  exact_path_model hm (arbitrary_rank2_ann1 hm)
end RankTwo
end MatchingCount
