import MatchWeightPerm
namespace MatchingCount.WeightedLower
open DenseLeaf

def fixedPairs {m : Nat} (T : Finset (Fin m)) (e : Equiv.Perm (Key m)) : Prop :=
  ∀ x, pairOf x∈T → e x=x

def stable {m : Nat} (P : Finset (Key m)→Prop) (T : Finset (Fin m)) : Prop :=
  ∀ e : Equiv.Perm (Key m), fixedPairs T e → ∀ B, P B ↔ P (B.map e.toEmbedding)

theorem stable_mem {m : Nat} (T : Finset (Fin m)) (x : Key m) (hx:pairOf x∈T) :
    stable (fun B=>x∈B) T := by
  intro e he B
  have H:=map_mem_at B e x
  rw [he x hx] at H
  exact H.symm

theorem stable_notMem {m : Nat} (T : Finset (Fin m)) (x : Key m) (hx:pairOf x∈T) :
    stable (fun B=>x∉B) T := by
  intro e he B
  exact not_congr (stable_mem T x hx e he B)

theorem stable_true {m : Nat} (T : Finset (Fin m)) :
    stable (fun _ : Finset (Key m)=>True) T := by simp [stable]

theorem pairSwap_fixed {m : Nat} (T : Finset (Fin m)) (i j : Fin m)
    (hi:i∉T) (hj:j∉T) : fixedPairs T (pairPerm m (Equiv.swap i j)) := by
  intro x hx
  apply pairPerm_fixed
  exact Equiv.swap_apply_of_ne_of_ne (fun h=>hi (h ▸ hx)) (fun h=>hj (h ▸ hx))

theorem flipPair_fixed {m : Nat} (T : Finset (Fin m)) (i : Fin m)
    (hi:i∉T) : fixedPairs T (flipPair i) := by
  intro x hx
  exact flip_fixed i x (fun h=>hi (h ▸ hx))

theorem fixed_touched {m : Nat} (T : Finset (Fin m)) (e : Equiv.Perm (Key m))
    (cs : State m) (ht:touched cs⊆T) (he:fixedPairs T e) : fixesState e cs :=
  fix_of_touched e cs (fun x hx=>he x (ht hx))

theorem out_mass_transport {m : Nat} (k : Key m) (r : Nat) (cs : State m) (T : Finset (Fin m))
    (ht:touched cs⊆T) (P : Finset (Key m)→Prop) (hP:stable P T)
    (x y : Key m) (e : Equiv.Perm (Key m)) (he:fixedPairs T e)
    (hp:PairPreserving e) (hp':PairPreserving e.symm) (hxy:e x=y) :
    mass k r cs (fun B=>P B ∧ x∉B)=mass k r cs (fun B=>P B ∧ y∉B) := by
  apply mass_transport k r cs _ _ e hp hp' (fixed_touched T e cs ht he)
  intro B
  have H:=map_mem_at B e x
  rw [hxy] at H
  exact and_congr (hP e he B) (not_congr H.symm)

theorem out_mass_equal {m : Nat} (k : Key m) (r : Nat) (cs : State m)
    (T : Finset (Fin m)) (ht:touched cs⊆T) (P : Finset (Key m)→Prop) (hP:stable P T)
    (x y : Key m) (hx:pairOf x∉T) (hy:pairOf y∉T) :
    mass k r cs (fun B=>P B ∧ x∉B)=mass k r cs (fun B=>P B ∧ y∉B) := by
  let e:=pairPerm m (Equiv.swap (pairOf x) (pairOf y))
  have he:fixedPairs T e:=pairSwap_fixed T _ _ hx hy
  have hp:PairPreserving e:=pairPerm_preserve _
  have hp':PairPreserving e.symm:=by dsimp [e]; rw [pairPerm_symm];exact pairPerm_preserve _
  have H:=out_mass_transport k r cs T ht P hP x (e x) e he hp hp' rfl
  have Hpair:pairOf (e x)=pairOf y := by
    rcases pair_same x with h|h
    · rw [h]
      simp [e,pairPerm_left,pairOf_left]
    · rw [h]
      simp [e,pairPerm_right,pairOf_right]
  by_cases h:e x=y
  · simpa [h] using H
  · let f:=flipPair (pairOf y)
    have hf:fixedPairs T f:=flipPair_fixed T _ hy
    have hfp:PairPreserving f:=flip_preserve _
    have hfp':PairPreserving f.symm:=by dsimp [f];rw [flip_other];exact flip_preserve _
    have hfy:f (e x)=y:=by
      rcases pair_same (e x) with h1|h1 <;> rcases pair_same y with h2|h2
      · exact False.elim (h (by rw [h1,h2,Hpair]))
      · rw [h1,Hpair,h2]
        simp [f,flipPair,pairOf_left,pairOf_right]
      · rw [h1,Hpair,h2]
        simp [f,flipPair,pairOf_left,pairOf_right]
      · exact False.elim (h (by rw [h1,h2,Hpair]))
    exact H.trans (out_mass_transport k r cs T ht P hP (e x) y f hf hfp hfp' hfy)

def emptyAt {m : Nat} (B : Finset (Key m)) (i : Fin m) : Prop :=
  left i∉B ∧ right i∉B

theorem empty_mass_equal {m : Nat} (k : Key m) (r : Nat) (cs : State m)
    (T : Finset (Fin m)) (ht:touched cs⊆T) (i j : Fin m) (hi:i∉T) (hj:j∉T) :
    mass k r cs (fun B=>emptyAt B i)=mass k r cs (fun B=>emptyAt B j) := by
  let e:=pairPerm m (Equiv.swap i j)
  have he:fixedPairs T e:=pairSwap_fixed T i j hi hj
  have hp:PairPreserving e:=pairPerm_preserve _
  have hp':PairPreserving e.symm:=by dsimp [e];rw [pairPerm_symm]; exact pairPerm_preserve _
  apply mass_transport k r cs _ _ e hp hp' (fixed_touched T e cs ht he)
  intro B
  have H1:=map_mem_at B e (left i)
  have H2:=map_mem_at B e (right i)
  have h1:e (left i)=left j:=by simp [e,pairPerm_left]
  have h2:e (right i)=right j:=by simp [e,pairPerm_right]
  rw [h1] at H1
  rw [h2] at H2
  exact and_congr (not_congr H1.symm) (not_congr H2.symm)

def freeKeys {m : Nat} (T : Finset (Fin m)) : Finset (Key m) :=
  Finset.univ.filter fun x=>pairOf x∉T

theorem freeKeys_card {m : Nat} (T : Finset (Fin m)) :
    (freeKeys T).card=2*(m-T.card) := by
  let F:Finset (Fin m):=Finset.univ\T
  have H : freeKeys T=F.map (lEmb m) ∪ F.map (rEmb m):=by
    ext x
    simp only [freeKeys,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_union,Finset.mem_map]
    constructor
    · intro hx
      have hF:pairOf x∈F:=by simp [F,hx]
      rcases pair_same x with h|h
      · exact Or.inl ⟨pairOf x,hF,h.symm⟩
      · exact Or.inr ⟨pairOf x,hF,h.symm⟩
    · rintro (⟨i,hi,rfl⟩|⟨i,hi,rfl⟩)
      · simpa [F,lEmb,pairOf_left] using hi
      · change pairOf (right i)∉T
        simpa [F,pairOf_right] using hi
  have hd:Disjoint (F.map (lEmb m)) (F.map (rEmb m)):=by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨i,_,hi⟩:=Finset.mem_map.mp hx
    obtain ⟨j,_,hj⟩:=Finset.mem_map.mp hy
    exact left_ne_right i j (hi.trans hj.symm)
  rw [H,Finset.card_union_of_disjoint hd,Finset.card_map,Finset.card_map]
  have hF:F.card=m-T.card:=by
    have H:=Finset.card_sdiff_of_subset (Finset.subset_univ T)
    simpa [F] using H
  rw [hF]
  omega

#print axioms out_mass_equal
#print axioms empty_mass_equal
#print axioms freeKeys_card
end MatchingCount.WeightedLower

