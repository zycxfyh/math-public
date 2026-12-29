import MatchCountModeExact
namespace MatchingCount.DenseMode
open DenseLeaf WeightedLower

def emptyMode (m k : Nat) : Nat := m-k+mode m k

theorem mode_step_le (m k : Nat) (hk:k<m) :
    mode m (k+1)≤mode m k+1 := by
  have hD:0<divisor m:=by unfold divisor;omega
  have H0:numerator (k+1)=numerator k+2*(k+2):=by unfold numerator;ring
  have hsmall:2*(k+2)<divisor m:=by unfold divisor;omega
  have H1:numerator k<(mode m k+1)*divisor m:=by
    apply Nat.lt_mul_of_div_lt _ hD
    change mode m k<mode m k+1
    omega
  have H2:numerator (k+1)<(mode m k+2)*divisor m:=by
    rw [H0,show (mode m k+2)*divisor m=(mode m k+1)*divisor m+divisor m by ring]
    omega
  have H3:mode m (k+1)<mode m k+2:=(Nat.div_lt_iff_lt_mul hD).mpr H2
  omega

theorem empty_mode_step (m k : Nat) (hk:k<m) :
    emptyMode m (k+1)≤emptyMode m k := by
  unfold emptyMode
  have H:=mode_step_le m k hk
  omega

theorem empty_mode_anti (m a b : Nat) (hab:a≤b) (hb:b≤m) :
    emptyMode m b≤emptyMode m a := by
  induction b with
  | zero =>
    have H:a=0:=by omega
    subst a
    exact le_rfl
  | succ b ih =>
    by_cases H:a=b+1
    · subst a;exact le_rfl
    · exact (empty_mode_step m b (by omega)).trans (ih (by omega) (by omega))

theorem empty_mode_lower (m k : Nat) (hm:0<m) (hk:k≤m) :
    (m+1)/4≤emptyMode m k := by
  have H:=empty_mode_anti m k m hk (le_rfl)
  simpa [emptyMode,mode_median m hm] using H

theorem free_out_count_general {m : Nat} (k : Key m) (hk:k.val+1≤m) (r : Nat)
    (T : Finset (Fin m)) (B : Finset (Key m)) (hB:B∈legalSets k r) :
    m-2*T.card≤((freeKeys T).filter fun x=>x∉B).card := by
  have hc:B.card=k.val+1:=(Finset.mem_powersetCard.mp (Finset.mem_filter.mp hB).1).2
  have HF:((freeKeys T).filter fun x=>x∉B)=(freeKeys T)\B:=by ext x;simp
  rw [HF,Finset.card_sdiff,freeKeys_card]
  have H:(B∩freeKeys T).card≤m:=by
    calc
      _ ≤ B.card := Finset.card_le_card Finset.inter_subset_left
      _ = k.val+1 := hc
      _ ≤ m := hk
  have HT:T.card≤m:=by
    simpa using Finset.card_le_card (Finset.subset_univ T)
  omega

theorem outside_mass_general {m : Nat} (k : Key m) (hk:k.val+1≤m) (r : Nat)
    (cs : State m) (T : Finset (Fin m)) (ht:touched cs⊆T)
    (P : Finset (Key m)→Prop) (hP:stable P T) (y : Key m) (hy:pairOf y∉T) :
    (m-2*T.card)*mass k r cs P≤2*(m-T.card)*mass k r cs (fun B=>P B ∧ y∉B) := by
  classical
  have H:=weighted_double_count k r cs (freeKeys T) P
    (fun (x:Key m) B=>x∉B) y
    (by
      intro x hx
      exact out_mass_equal k r cs T ht P hP x y (Finset.mem_filter.mp hx).2 hy)
    (m-2*T.card) (by
      intro B hB
      convert free_out_count_general k hk r T B hB using 2
      ext i;simp)
  rw [freeKeys_card] at H
  exact H

theorem empty_count_general {m : Nat} (k : Key m) (hk:k.val+1≤m) (r : Nat)
    (B : Finset (Key m)) (hB:B∈legalSets k r) :
    (emptyPairs B).card=m-(k.val+1)+r := by
  have H : emptyPairs B=Finset.univ \ (leftSet B∪rightSet B):=by
    ext i
    have h1:i∈emptyPairs B ↔ emptyAt B i:=⟨fun h=>(Finset.mem_filter.mp h).2,
      fun h=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩
    rw [h1]
    simp [emptyAt,leftSet,rightSet]
  have hBcard:B.card=k.val+1:=(Finset.mem_powersetCard.mp (Finset.mem_filter.mp hB).1).2
  have hR:(fullPairs B).card=r:=(Finset.mem_filter.mp hB).2
  have hU:=Finset.card_union_add_card_inter (leftSet B) (rightSet B)
  have hSide:=sideSets_card B
  rw [← full_inter,hR,hSide,hBcard] at hU
  rw [H,Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin]
  omega

theorem free_empty_general {m : Nat} (k : Key m) (hk:k.val+1≤m) (r : Nat)
    (T : Finset (Fin m)) (B : Finset (Key m)) (hB:B∈legalSets k r) :
    m-(k.val+1)+r-T.card≤(((Finset.univ : Finset (Fin m))\T).filter fun i=>emptyAt B i).card := by
  have H:(((Finset.univ : Finset (Fin m))\T).filter fun i=>emptyAt B i)=emptyPairs B\T:=by
    ext i
    simp [emptyPairs,and_comm]
  rw [H,Finset.card_sdiff,empty_count_general k hk r B hB]
  have HT:(T∩emptyPairs B).card≤T.card:=Finset.card_le_card Finset.inter_subset_left
  omega

theorem empty_mass_general {m : Nat} (k : Key m) (hk:k.val+1≤m) (r : Nat)
    (cs : State m) (T : Finset (Fin m)) (ht:touched cs⊆T) (y : Fin m) (hy:y∉T) :
    (m-(k.val+1)+r-T.card)*potential k r cs≤(m-T.card)*mass k r cs (fun B=>emptyAt B y) := by
  classical
  have H:=weighted_double_count k r cs ((Finset.univ : Finset (Fin m))\T)
    (fun _=>True) (fun i B=>emptyAt B i) y
    (by
      intro i hi
      simpa only [true_and] using empty_mass_equal k r cs T ht i y (Finset.mem_sdiff.mp hi).2 hy)
    (m-(k.val+1)+r-T.card) (by
      intro B hB
      convert free_empty_general k hk r T B hB using 2
      ext i;simp)
  have hcard:((Finset.univ : Finset (Fin m))\T).card=m-T.card:=by
    simpa using Finset.card_sdiff_of_subset (Finset.subset_univ T)
  rw [hcard] at H
  have HP:mass k r cs (fun _=>True)=potential k r cs:=by simp [mass,potential]
  have HE:mass k r cs (fun B=>True ∧ emptyAt B y)=mass k r cs (fun B=>emptyAt B y):=
    mass_congr k r cs _ _ (fun B=>by simp)
  rw [HP,HE] at H
  exact H

#print axioms empty_mode_lower
#print axioms outside_mass_general
#print axioms empty_mass_general
end MatchingCount.DenseMode

