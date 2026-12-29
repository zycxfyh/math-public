import MatchCountMode
namespace MatchingCount.DenseMode
open DenseLeaf WeightedLower

theorem full_inter {m : Nat} (B : Finset (Key m)) :
    fullPairs B=leftSet B∩rightSet B := by
  ext i
  simp [fullPairs,leftSet,rightSet]

def toTag {m : Nat} (B : Finset (Key m)) : Tag m :=
  ⟨fullPairs B,⟨(leftSet B∪rightSet B)\fullPairs B,leftSet B\fullPairs B⟩⟩

theorem toTag_mem {m : Nat} (k : Key m) (r s : Nat) (hk:2*r+s=k.val+1)
    (B : Finset (Key m)) (hB:B∈legalSets k r) : toTag B∈tags m r s := by
  have hA:(fullPairs B).card=r:=(Finset.mem_filter.mp hB).2
  have hcard:B.card=k.val+1:=(Finset.mem_powersetCard.mp (Finset.mem_filter.mp hB).1).2
  have hU:=Finset.card_union_add_card_inter (leftSet B) (rightSet B)
  have hSide:=sideSets_card B
  rw [← full_inter,hA,hSide,hcard] at hU
  have hsub:fullPairs B⊆leftSet B∪rightSet B:=by
    rw [full_inter]
    exact Finset.inter_subset_left.trans Finset.subset_union_left
  have hS:((leftSet B∪rightSet B)\fullPairs B).card=s:=by
    rw [Finset.card_sdiff_of_subset hsub,hA]
    omega
  have hSsub:(leftSet B∪rightSet B)\fullPairs B⊆Finset.univ\fullPairs B:=by
    intro i hi
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,(Finset.mem_sdiff.mp hi).2⟩
  have hTsub:leftSet B\fullPairs B⊆(leftSet B∪rightSet B)\fullPairs B:=by
    intro i hi
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mp hi).1),(Finset.mem_sdiff.mp hi).2⟩
  apply Finset.mem_sigma.mpr
  refine ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,hA⟩,?_⟩
  apply Finset.mem_sigma.mpr
  exact ⟨Finset.mem_powersetCard.mpr ⟨hSsub,hS⟩,Finset.mem_powerset.mpr hTsub⟩

theorem encode_toTag {m : Nat} (B : Finset (Key m)) : encode (toTag B)=B := by
  ext x
  rcases pair_same x with h|h
  · rw [h,left_encode]
    simp only [toTag,fullPairs,leftSet,Finset.mem_sdiff,Finset.mem_filter,Finset.mem_univ,true_and]
    tauto
  · rw [h,right_encode]
    simp only [toTag,fullPairs,leftSet,rightSet,Finset.mem_sdiff,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_union]
    tauto

theorem legalSets_exact {m : Nat} (k : Key m) (r s : Nat) (hk:2*r+s=k.val+1) :
    (legalSets k r).card=Nat.choose m r*Nat.choose (m-r) s*2^s := by
  classical
  have H : (tags m r s).image encode=legalSets k r := by
    ext B
    constructor
    · intro hB
      obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hB
      refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,?_⟩,?_⟩
      · rw [encode_card z hz,hk]
      · rw [encoded_full,(tag_mem z hz).1]
    · intro hB
      exact Finset.mem_image.mpr ⟨toTag B,toTag_mem k r s hk B hB,encode_toTag B⟩
  rw [← H,Finset.card_image_of_injOn encode_injOn,tags_card]

theorem legalSets_A {m : Nat} (k : Key m) (r : Nat) (hr:2*r≤k.val+1) :
    (legalSets k r).card=A m (k.val+1) r := by
  unfold A
  exact legalSets_exact k r _ (by omega)

theorem mode_maximizes_legalSets {m : Nat} (k : Key m) (hk:k.val+1≤m) :
    (∀ r,2*r≤k.val+1→(legalSets k r).card≤(legalSets k (mode m (k.val+1))).card) ∧
    (∀ r,2*r≤k.val+1→mode m (k.val+1)<r→
      (legalSets k r).card<(legalSets k (mode m (k.val+1))).card) := by
  obtain ⟨h1,h2,h3⟩:=mode_largest m (k.val+1) (by omega) hk
  constructor
  · intro r hr
    rw [legalSets_A k r hr,legalSets_A k _ h1]
    exact h2 r hr
  · intro r hr hgt
    rw [legalSets_A k r hr,legalSets_A k _ h1]
    exact h3 r hr hgt

#print axioms encode_toTag
#print axioms legalSets_exact
#print axioms mode_maximizes_legalSets
end MatchingCount.DenseMode

