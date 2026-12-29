import MatchWeightDoubleCount
namespace MatchingCount.WeightedLower
open DenseLeaf

instance emptyAtDecidable {m : Nat} (B : Finset (Key m)) (i : Fin m) : Decidable (emptyAt B i) :=
  inferInstanceAs (Decidable (left i∉B ∧ right i∉B))

def leftSet {m : Nat} (B : Finset (Key m)) : Finset (Fin m) :=
  Finset.univ.filter fun i=>left i∈B
def rightSet {m : Nat} (B : Finset (Key m)) : Finset (Fin m) :=
  Finset.univ.filter fun i=>right i∈B
def emptyPairs {m : Nat} (B : Finset (Key m)) : Finset (Fin m) :=
  Finset.univ.filter fun i=>emptyAt B i

theorem sideSets_card {m : Nat} (B : Finset (Key m)) :
    (leftSet B).card+(rightSet B).card=B.card := by
  have H : (leftSet B).map (lEmb m) ∪ (rightSet B).map (rEmb m)=B := by
    ext x
    constructor
    · intro h
      rcases Finset.mem_union.mp h with h|h
      · obtain ⟨i,hi,rfl⟩:=Finset.mem_map.mp h
        exact (Finset.mem_filter.mp hi).2
      · obtain ⟨i,hi,rfl⟩:=Finset.mem_map.mp h
        exact (Finset.mem_filter.mp hi).2
    · intro hx
      rcases pair_same x with h|h
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_map.mpr
          ⟨pairOf x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa only [← h] using hx⟩,h.symm⟩))
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_map.mpr
          ⟨pairOf x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa only [← h] using hx⟩,h.symm⟩))
  have hd:Disjoint ((leftSet B).map (lEmb m)) ((rightSet B).map (rEmb m)):=by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨i,_,hi⟩:=Finset.mem_map.mp hx
    obtain ⟨j,_,hj⟩:=Finset.mem_map.mp hy
    exact left_ne_right i j (hi.trans hj.symm)
  have h:=congrArg Finset.card H
  rw [Finset.card_union_of_disjoint hd,Finset.card_map,Finset.card_map] at h
  exact h

theorem empty_count {m : Nat} (hm:3≤m) (r : Nat)
    (B : Finset (Key m)) (hB:B∈legalSets (medianKey hm) r) :
    (emptyPairs B).card=r := by
  have H : emptyPairs B = Finset.univ \ (leftSet B ∪ rightSet B) := by
    ext i
    have h1 : i∈emptyPairs B ↔ emptyAt B i := ⟨fun h=>(Finset.mem_filter.mp h).2,fun h=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩
    rw [h1]
    simp [emptyAt,leftSet,rightSet]
  have H2 : fullPairs B=leftSet B ∩ rightSet B:=by
    ext i
    simp [fullPairs,leftSet,rightSet]
  have hcB:B.card=m:=by
    have H:=(Finset.mem_powersetCard.mp (Finset.mem_filter.mp hB).1).2
    simpa [medianKey,Nat.sub_add_cancel (by omega : 1≤m)] using H
  have hcR:(fullPairs B).card=r:=(Finset.mem_filter.mp hB).2
  have hU:=Finset.card_union_add_card_inter (leftSet B) (rightSet B)
  have hS:=sideSets_card B
  rw [← H2,hcR,hS,hcB] at hU
  rw [H,Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin]
  omega

theorem free_empty_count {m : Nat} (hm:3≤m) (r : Nat) (T : Finset (Fin m))
    (B : Finset (Key m)) (hB:B∈legalSets (medianKey hm) r) :
    r-T.card≤(((Finset.univ : Finset (Fin m))\T).filter fun i=>emptyAt B i).card := by
  have H : (((Finset.univ : Finset (Fin m))\T).filter fun i=>emptyAt B i) = emptyPairs B \ T := by
    ext i
    simp [emptyPairs,and_comm]
  rw [H,Finset.card_sdiff,empty_count hm r B hB]
  have HT:(T∩emptyPairs B).card≤T.card:=Finset.card_le_card Finset.inter_subset_left
  omega

theorem empty_mass_bound {m : Nat} (hm:3≤m) (r : Nat) (cs : State m)
    (T : Finset (Fin m)) (ht:touched cs⊆T) (y : Fin m) (hy:y∉T) :
    (r-T.card)*potential (medianKey hm) r cs ≤
      (m-T.card)*mass (medianKey hm) r cs (fun B=>emptyAt B y) := by
  classical
  have H:=weighted_double_count (medianKey hm) r cs ((Finset.univ : Finset (Fin m))\T)
    (fun _=>True) (fun i B=>emptyAt B i) y
    (by
      intro i hi
      simpa only [true_and] using empty_mass_equal (medianKey hm) r cs T ht i y (Finset.mem_sdiff.mp hi).2 hy)
    (r-T.card) (by
      intro B hB
      convert free_empty_count hm r T B hB using 2
      ext i; simp)
  have hcard:((Finset.univ : Finset (Fin m))\T).card=m-T.card:=by
    simpa using Finset.card_sdiff_of_subset (Finset.subset_univ T)
  rw [hcard] at H
  have HP : mass (medianKey hm) r cs (fun _=>True)=potential (medianKey hm) r cs := by simp [mass,potential]
  have HE : mass (medianKey hm) r cs (fun B=>True ∧ emptyAt B y)=mass (medianKey hm) r cs (fun B=>emptyAt B y) := by
    unfold mass
    apply Finset.sum_congr rfl
    intro B hB
    by_cases h:emptyAt B y <;> simp [h]
  rw [HP,HE] at H
  exact H

#print axioms empty_count
#print axioms empty_mass_bound
end MatchingCount.WeightedLower

