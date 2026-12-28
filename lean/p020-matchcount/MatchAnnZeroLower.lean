import MatchAnnZeroOrder
namespace MatchingCount.RankTwo.AnnZero

def lossKey {m : Nat} (p : Order m) (c : Constraint m) : Option (Key m) :=
  if p c.1 < p c.2 then some c.2 else if p c.2 < p c.1 then some c.1 else none

-- If the only possible reversal of a strict comparison has the higher
-- endpoint x, avoiding a loss labelled x preserves every comparison.
theorem agrees_of_flip {m : Nat} (p q : Order m) (hi : Function.Injective p) (x a b : Key m)
    (flip : ∀ c d, p c < p d → ¬q c < q d → d=x)
    (h : lossKey p (a,b) ≠ some x) : p a < p b ↔ q a < q b := by
  by_cases hab : p a < p b
  · have hg : q a < q b := by
      by_contra hbad
      have hL : lossKey p (a,b) = some b := by simp [lossKey,hab]
      exact h (hL.trans (congrArg some (flip a b hab hbad)))
    simp [hab,hg]
  · by_cases hba : p b < p a
    · have hg : q b < q a := by
        by_contra hbad
        have hL : lossKey p (a,b) = some a := by simp [lossKey,hab,hba]
        exact h (hL.trans (congrArg some (flip b a hba hbad)))
      simp [hab,not_lt_of_ge (le_of_lt hg)]
    · have he : a=b := hi (le_antisymm (le_of_not_gt hba) (le_of_not_gt hab))
      subst b
      simp

theorem baseline_answer {m : Nat} (hm : 2≤m) (t : Tree m)
    (hc : Correct (target (by omega : 0<m)) (some 0) [] t) : eval (baseline hm) t = key2 hm := by
  apply baseline_inj hm
  have he := hc (baseline hm) (baseline_legal_zero hm) (by simp [Respects])
  exact he

theorem baseline_lower {m : Nat} (hm : 2≤m) (t : Tree m)
    (hc : Correct (target (by omega : 0<m)) (some 0) [] t) : 2*m-2 ≤ actualCost (baseline hm) t := by
  let path := trace (baseline hm) t
  let losses := path.filterMap (lossKey (baseline hm))
  have hout := baseline_answer hm t hc
  have hcover : ∀ x : Key m, x ≠ key0 hm → x ≠ key1 hm → x ∈ losses := by
    intro x h0 h1
    by_contra hmissing
    by_cases h2:x=key2 hm
    · subst x
      have he := trace_agreement (baseline hm) (switched hm) t (by
        intro c hmem
        apply agrees_of_flip _ _ (baseline_inj hm) _ _ _ (switched_flip hm)
        intro hx
        apply hmissing
        exact List.mem_filterMap.mpr ⟨c,hmem,hx⟩)
      have hcorrect := hc (switched hm) (switched_legal hm) (by simp [Respects])
      rw [he,hout] at hcorrect
      exact switched_changes_answer hm hcorrect
    · have hx : 3 ≤ x.val := by
        have ha : x.val ≠ 0 := fun he => h0 (Fin.ext he)
        have hb : x.val ≠ 1 := fun he => h1 (Fin.ext he)
        have hh : x.val ≠ 2 := fun he => h2 (Fin.ext he)
        omega
      have he := trace_agreement (baseline hm) (insertSecond hm x hx) t (by
        intro c hmem
        apply agrees_of_flip _ _ (baseline_inj hm) _ _ _ (insert_flip hm x hx)
        intro he
        apply hmissing
        exact List.mem_filterMap.mpr ⟨c,hmem,he⟩)
      have hcorrect := hc (insertSecond hm x hx) (insert_legal hm x hx) (by simp [Respects])
      rw [he,hout] at hcorrect
      exact insert_changes_answer hm x hx hcorrect
  have hsub : (Finset.univ.erase (key0 hm)).erase (key1 hm) ⊆ losses.toFinset := by
    intro x hx
    have h1 := Finset.mem_erase.mp hx
    have h0 := Finset.mem_erase.mp h1.2
    exact List.mem_toFinset.mpr (hcover x h0.1 h1.1)
  have hc1 := Finset.card_le_card hsub
  have hc2 := List.toFinset_card_le losses
  have hc3 : losses.length ≤ path.length := List.length_filterMap_le (lossKey (baseline hm)) path
  have hn : key1 hm ≠ key0 hm := by intro h; have he:=congrArg Fin.val h; change 1=0 at he; omega
  have hm1 : key1 hm ∈ Finset.univ.erase (key0 hm) := by simp [hn]
  have huc : ((Finset.univ.erase (key0 hm)).erase (key1 hm)).card = 2*m-2 := by
    rw [Finset.card_erase_of_mem hm1,Finset.card_erase_of_mem (Finset.mem_univ (key0 hm))]
    simp; omega
  rw [huc] at hc1
  have hpath : path.length = actualCost (baseline hm) t := trace_length _ _
  omega

theorem rank2_ann0_lower {m : Nat} (hm : 2≤m) (t : Tree m)
    (h : Correct (target (by omega : 0<m)) (some 0) [] t) : 2*m-2 ≤ height t :=
  (baseline_lower hm t h).trans (actualCost_le_height _ _)
end MatchingCount.RankTwo.AnnZero
