import MatchWeightMassEqual
namespace MatchingCount.WeightedLower
open DenseLeaf

open Classical in
theorem weighted_double_count {m : Nat} {ι : Type*} [DecidableEq ι]
    (k : Key m) (r : Nat) (cs : State m) (U : Finset ι)
    (P : Finset (Key m)→Prop) (R : ι→Finset (Key m)→Prop)
    (z : ι) (h : ∀ i∈U, mass k r cs (fun B=>P B ∧ R i B)=mass k r cs (fun B=>P B ∧ R z B))
    (L : Nat) (hl : ∀ B∈legalSets k r, L≤(U.filter fun i=>R i B).card) :
    L*mass k r cs P ≤ U.card*mass k r cs (fun B=>P B ∧ R z B) := by
  classical
  have H1 : ∑ i∈U, mass k r cs (fun B=>P B ∧ R i B)=U.card*mass k r cs (fun B=>P B ∧ R z B) := by
    rw [Finset.sum_congr rfl h,Finset.sum_const,nsmul_eq_mul]
    simp
  have H2 : ∑ i∈U, mass k r cs (fun B=>P B ∧ R i B)=
      ∑ B∈legalSets k r, (if P B then ((U.filter fun i=>R i B).card)*value k r B cs else 0) := by
    unfold mass
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro B hB
    by_cases hp:P B
    · simp only [hp,true_and,if_true]
      rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
      simp
    · simp [hp]
  rw [← H1,H2]
  unfold mass
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro B hB
  by_cases hp:P B
  · simp only [hp,if_true]
    exact Nat.mul_le_mul_right _ (hl B hB)
  · simp [hp]

theorem free_out_count {m : Nat} (hm:3≤m) (r : Nat) (T : Finset (Fin m))
    (B : Finset (Key m)) (hB:B∈legalSets (medianKey hm) r) :
    m-2*T.card≤((freeKeys T).filter fun x=>x∉B).card := by
  have hc : B.card=m:=by
    have H:=(Finset.mem_powersetCard.mp (Finset.mem_filter.mp hB).1).2
    simpa [medianKey,Nat.sub_add_cancel (by omega : 1≤m)] using H
  have HF : ((freeKeys T).filter fun x=>x∉B)=(freeKeys T)\B := by
    ext x; simp
  rw [HF,Finset.card_sdiff,freeKeys_card]
  have H : (B∩freeKeys T).card≤m:=by
    calc
      _ ≤ B.card := Finset.card_le_card Finset.inter_subset_left
      _ = m := hc
  have HT:T.card≤m:=by
    have H:=Finset.card_le_card (Finset.subset_univ T)
    simpa using H
  omega

theorem outside_mass_bound {m : Nat} (hm:3≤m) (r : Nat) (cs : State m)
    (T : Finset (Fin m)) (ht:touched cs⊆T) (P : Finset (Key m)→Prop) (hP:stable P T)
    (y : Key m) (hy:pairOf y∉T) :
    (m-2*T.card)*mass (medianKey hm) r cs P ≤
      2*(m-T.card)*mass (medianKey hm) r cs (fun B=>P B ∧ y∉B) := by
  classical
  have H:=weighted_double_count (medianKey hm) r cs (freeKeys T) P
    (fun (x:Key m) B=>x∉B) y
    (by
      intro x hx
      exact out_mass_equal (medianKey hm) r cs T ht P hP x y (Finset.mem_filter.mp hx).2 hy)
    (m-2*T.card) (by
      intro B hB
      convert free_out_count hm r T B hB using 2
      ext i; simp)
  rw [freeKeys_card] at H
  exact H


#print axioms weighted_double_count
#print axioms outside_mass_bound
end MatchingCount.WeightedLower

