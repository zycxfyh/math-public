import MatchFullStrong

namespace MatchingCount.SharpLeaf
variable {K : Type*} [Fintype K] [DecidableEq K]

def rankPrefix (rank : K → Nat) (k : Nat) : Finset K :=
  Finset.univ.filter (fun x => rank x < k)

theorem star_output (rank : K → Nat) (k : Nat) (B : Finset K) (w u : K)
    (hw : w ∈ B) (hu : u ∉ B) (hB : B.card = k)
    (inj : Function.Injective rank)
    (rankCard : ∀ x, (rankPrefix rank (rank x)).card = rank x)
    (P : Finset K → Prop) (promised : P (rankPrefix rank k))
    (not_replacement : ¬ P (insert u (B.erase w)))
    (inside : ∀ x ∈ B, x ≠ w → rank x < rank w)
    (outside : ∀ x, x ∉ B → x ≠ u → rank w < rank x) :
    rank w + 1 = k := by
  have he : (B.erase w).card + 1 = k := by
    have H := Finset.card_erase_of_mem hw
    have hpos : 0 < B.card := Finset.card_pos.mpr ⟨w,hw⟩
    omega
  have huw : u ≠ w := by
    intro H
    subst u
    exact hu hw
  have hlu : rank u ≠ rank w := fun h => huw (inj h)
  by_cases hlow : rank u < rank w
  · have hp : rankPrefix rank (rank w) = insert u (B.erase w) := by
      ext x
      simp only [rankPrefix, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_erase]
      constructor
      · intro hx
        by_cases hxu : x = u
        · exact Or.inl hxu
        · right
          have hxb : x ∈ B := by
            by_contra H
            have hh := outside x H hxu
            omega
          have hxw : x ≠ w := by
            intro H
            subst x
            omega
          exact ⟨hxw,hxb⟩
      · intro hx
        rcases hx with H | ⟨Hxw,Hxb⟩
        · subst x
          exact hlow
        · exact inside x Hxb Hxw
    have hcard : (insert u (B.erase w)).card = k := by
      have hnot : u ∉ B.erase w := fun h => hu (Finset.mem_of_mem_erase h)
      rw [Finset.card_insert_of_notMem hnot]
      omega
    have hr := rankCard w
    rw [hp,hcard] at hr
    rw [hr,hp] at promised
    exact False.elim (not_replacement promised)
  · have hhigh : rank w < rank u := by omega
    have hp : rankPrefix rank (rank w) = B.erase w := by
      ext x
      simp only [rankPrefix, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_erase]
      constructor
      · intro hx
        have hxw : x ≠ w := by
          intro H
          subst x
          omega
        have hxu : x ≠ u := by
          intro H
          subst x
          omega
        have hxb : x ∈ B := by
          by_contra H
          have hh := outside x H hxu
          omega
        exact ⟨hxw,hxb⟩
      · intro ⟨Hxw,Hxb⟩
        exact inside x Hxb Hxw
    have hr := rankCard w
    rw [hp] at hr
    omega

/-- The actual immutable query word has no query to the exceptional outside
key u. The star is enough: no need to sort top internally. -/
noncomputable def starWord (B : Finset K) (w u : K) : List (K × K) :=
  ((B.erase w).toList.map (fun x => (x,w))) ++
    ((Finset.univ \ insert u B).toList.map (fun y => (w,y)))

theorem starWord_length (B : Finset K) (w u : K)
    (hw : w ∈ B) (hu : u ∉ B) :
    (starWord B w u).length + 2 = Fintype.card K := by
  have hc₁ := Finset.card_erase_of_mem hw
  have hc₂ := Finset.card_insert_of_notMem hu
  have hsub : insert u B ⊆ (Finset.univ : Finset K) := by simp
  have hl := Finset.card_le_card hsub
  rw [hc₂, Finset.card_univ] at hl
  have hpos : 0 < B.card := Finset.card_pos.mpr ⟨w,hw⟩
  have hd : ((Finset.univ : Finset K) \ insert u B).card = Fintype.card K - (insert u B).card := by
    rw [Finset.card_sdiff]
    simp
  -- Expected native card_sdiff spelling/signature to verify with #check.
  -- The needed equality is card(univ \ insert u B)=card_univ-card(insert u B).
  simp only [starWord, List.length_append, List.length_map,
    Finset.length_toList]
  rw [hc₁, hd, hc₂]
  omega

end MatchingCount.SharpLeaf
