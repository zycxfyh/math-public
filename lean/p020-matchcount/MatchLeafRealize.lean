import MatchLeafFamily
namespace MatchingCount.DenseLeaf
open FullPair

def fullPairs {m : Nat} (B : Finset (Key m)) : Finset (Fin m) :=
  Finset.univ.filter fun j => left j ∈ B ∧ right j ∈ B

def placedKey {m : Nat} (B : Finset (Key m)) (x : Key m) : Nat :=
  if x∈B then x.val else 2*m+x.val

theorem placed_inj {m : Nat} (B : Finset (Key m)) : Function.Injective (placedKey B) := by
  intro a b h
  have ha:=a.isLt
  have hb:=b.isLt
  unfold placedKey at h
  apply Fin.ext
  split_ifs at h <;> omega

theorem placed_cross {m : Nat} (B : Finset (Key m)) (a b : Key m) (ha : a∈B) (hb : b∉B) :
    placedKey B a < placedKey B b := by
  simp [placedKey,ha,hb]
  have h:=a.isLt
  omega

theorem placed_top {m : Nat} (B : Finset (Key m)) (k : Key m) (hB : B.card=k.val+1) :
    top (rankOrder (placedKey B)) k=B := by
  ext x
  simp only [top,Finset.mem_filter,Finset.mem_univ,true_and]
  by_cases hx : x∈B
  · simp only [hx,iff_true]
    have hs : beforeSet (placedKey B) x ⊆ B.erase x := by
      intro j hj
      have hlt:placedKey B j<placedKey B x:=(Finset.mem_filter.mp hj).2
      refine Finset.mem_erase.mpr ⟨?_,?_⟩
      · intro he
        subst j
        exact (lt_irrefl _) hlt
      · by_contra hn
        exact (not_lt_of_ge (le_of_lt (placed_cross B x j hx hn))) hlt
    have H:=Finset.card_le_card hs
    rw [Finset.card_erase_of_mem hx,hB] at H
    change (beforeSet (placedKey B) x).card≤k.val
    omega
  · simp only [hx,iff_false]
    have hs : B ⊆ beforeSet (placedKey B) x := by
      intro j hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,placed_cross B j x hj hx⟩
    have H:=Finset.card_le_card hs
    rw [hB] at H
    change ¬ (beforeSet (placedKey B) x).card≤k.val
    omega

theorem pairCount_top {m : Nat} (p : Order m) (k : Key m) :
    pairCount p k=(fullPairs (top p k)).card := by
  simp [pairCount,fullPairs,top]

theorem family_realize {m : Nat} (B : Finset (Key m)) (k : Key m) (r : Nat)
    (hB : B.card=k.val+1) (hr : (fullPairs B).card=r) :
    ∃ p, family k (some r) B p := by
  refine ⟨rankOrder (placedKey B),⟨rankOrder_inj _ (placed_inj B),?_⟩,placed_top B k hB⟩
  change pairCount (rankOrder (placedKey B)) k=r
  rw [pairCount_top,placed_top B k hB,hr]

def legalSets {m : Nat} (k : Key m) (r : Nat) : Finset (Finset (Key m)) :=
  (Finset.univ.powersetCard (k.val+1)).filter fun B=>(fullPairs B).card=r

theorem legalSets_bound {m : Nat} (k : Key m) (r : Nat) (t : Tree m)
    (hc : Correct k (some r) [] t) (C : Nat)
    (hb : ∀ p, Legal k (some r) p → actualCost p t≤C) :
    (legalSets k r).card * 2^k.val≤2^C := by
  apply family_cost_lower k (some r) _ _ t hc C hb
  intro B h
  rcases Finset.mem_filter.mp h with ⟨hB,hr⟩
  exact family_realize B k r (Finset.mem_powersetCard.mp hB).2 hr

#print axioms family_realize
#print axioms legalSets_bound
end MatchingCount.DenseLeaf

