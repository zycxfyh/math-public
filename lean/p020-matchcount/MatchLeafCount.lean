import MatchLeafRealize
namespace MatchingCount.DenseLeaf

abbrev Tag (m : Nat) := Σ _ : Finset (Fin m), Σ _ : Finset (Fin m), Finset (Fin m)

def tags (m r s : Nat) : Finset (Tag m) :=
  ((Finset.univ : Finset (Fin m)).powersetCard r).sigma fun A =>
    ((Finset.univ \ A).powersetCard s).sigma fun S => S.powerset

def lEmb (m : Nat) : Fin m ↪ Key m := ⟨left,pair_left_inj⟩
def rEmb (m : Nat) : Fin m ↪ Key m :=
  ⟨right,by
    intro a b h
    have H:=congrArg Fin.val h
    change 2*a.val+1=2*b.val+1 at H
    exact Fin.ext (by omega)⟩

def encode {m : Nat} (z : Tag m) : Finset (Key m) :=
  (z.1 ∪ z.2.2).map (lEmb m) ∪
    (z.1 ∪ (z.2.1 \ z.2.2)).map (rEmb m)

theorem left_ne_right {m : Nat} (i j : Fin m) : left i ≠ right j := by
  intro h
  have H:=congrArg Fin.val h
  change 2*i.val=2*j.val+1 at H
  omega

theorem tag_mem {m r s : Nat} (z : Tag m) (hz : z∈tags m r s) :
    z.1.card=r ∧ z.2.1.card=s ∧ Disjoint z.1 z.2.1 ∧ z.2.2⊆z.2.1 := by
  have H := Finset.mem_sigma.mp hz
  have H2 := Finset.mem_sigma.mp H.2
  have H3:=Finset.mem_powersetCard.mp H.1
  have H4:=Finset.mem_powersetCard.mp H2.1
  refine ⟨H3.2,H4.2,?_,Finset.mem_powerset.mp H2.2⟩
  apply Finset.disjoint_left.mpr
  intro j hA hS
  exact (Finset.mem_sdiff.mp (H4.1 hS)).2 hA

theorem left_encode {m : Nat} (z : Tag m) (j : Fin m) :
    left j∈encode z ↔ j∈z.1 ∨ j∈z.2.2 := by
  simp only [encode,Finset.mem_union,Finset.mem_map]
  constructor
  · rintro (⟨i,hi,he⟩|⟨i,hi,he⟩)
    · have H : i=j := pair_left_inj he
      simpa [H] using hi
    · exact False.elim (left_ne_right j i he.symm)
  · intro h
    exact Or.inl ⟨j,h,rfl⟩

theorem right_encode {m : Nat} (z : Tag m) (j : Fin m) :
    right j∈encode z ↔ j∈z.1 ∨ (j∈z.2.1 ∧ j∉z.2.2) := by
  simp only [encode,Finset.mem_union,Finset.mem_map]
  constructor
  · rintro (⟨i,hi,he⟩|⟨i,hi,he⟩)
    · exact False.elim (left_ne_right i j he)
    · have H : i=j := (rEmb m).injective he
      simpa [H] using hi
  · intro h
    exact Or.inr ⟨j,by simpa using h,rfl⟩

theorem encoded_full {m : Nat} (z : Tag m) : fullPairs (encode z)=z.1 := by
  ext j
  simp only [fullPairs,Finset.mem_filter,Finset.mem_univ,true_and,left_encode,right_encode]
  tauto

theorem encoded_single {m r s : Nat} (z : Tag m) (hz : z∈tags m r s) (j : Fin m) :
    (left j∈encode z ∨ right j∈encode z) ↔ j∈z.1 ∪ z.2.1 := by
  have ht: z.2.2⊆z.2.1 := (tag_mem z hz).2.2.2
  rw [left_encode,right_encode,Finset.mem_union]
  have H : j∈z.2.2 → j∈z.2.1 := fun h=>ht h
  tauto

set_option maxHeartbeats 500000 in
theorem encode_injOn {m r s : Nat} :
    Set.InjOn (@encode m) (↑(tags m r s) : Set (Tag m)) := by
  intro x hx y hy he
  have hx' : x∈tags m r s := hx
  have hy' : y∈tags m r s := hy
  have hA : x.1=y.1 := by rw [← encoded_full x,← encoded_full y,he]
  have hS : x.2.1=y.2.1 := by
    ext j
    have Hx := encoded_single x hx' j
    have Hy := encoded_single y hy' j
    rw [he] at Hx
    have H:=Hx.symm.trans Hy
    rw [Finset.mem_union,Finset.mem_union,hA] at H
    have dx := Finset.disjoint_left.mp (tag_mem x hx').2.2.1
    have dy := Finset.disjoint_left.mp (tag_mem y hy').2.2.1
    have hxj : j∈x.2.1 → j∉y.1 := by
      intro h h'
      exact dx (hA.symm ▸ h') h
    have hyj : j∈y.2.1 → j∉y.1 := fun h h' => dy h' h
    tauto
  have hT : x.2.2=y.2.2 := by
    ext j
    have Hx:=left_encode x j
    have Hy:=left_encode y j
    rw [he] at Hx
    have H:=Hx.symm.trans Hy
    rw [hA] at H
    have dx:=Finset.disjoint_left.mp (tag_mem x hx').2.2.1
    have dy:=Finset.disjoint_left.mp (tag_mem y hy').2.2.1
    have tx:= (tag_mem x hx').2.2.2
    have ty:= (tag_mem y hy').2.2.2
    have hxj : j∈x.2.2 → j∉y.1 := by
      intro h h'
      exact dx (hA.symm ▸ h') (tx h)
    have hyj : j∈y.2.2 → j∉y.1 := fun h h' =>dy h' (ty h)
    tauto
  rcases x with ⟨A,S,T⟩
  rcases y with ⟨A',S',T'⟩
  dsimp at hA hS hT
  subst A'; subst S'; subst T'
  rfl

theorem encode_card {m r s : Nat} (z : Tag m) (hz : z∈tags m r s) :
    (encode z).card=2*r+s := by
  obtain ⟨hA,hS,hd,hT⟩ := tag_mem z hz
  have hdu : Disjoint ((z.1 ∪ z.2.2).map (lEmb m))
      ((z.1 ∪ (z.2.1 \ z.2.2)).map (rEmb m)) := by
    apply Finset.disjoint_left.mpr
    intro j hl hr
    obtain ⟨a,_,ha⟩:=Finset.mem_map.mp hl
    obtain ⟨b,_,hb⟩:=Finset.mem_map.mp hr
    exact left_ne_right a b (ha.trans hb.symm)
  have hdt : Disjoint z.1 z.2.2 := hd.mono_right hT
  have hds : Disjoint z.1 (z.2.1 \ z.2.2) := hd.mono_right Finset.sdiff_subset
  rw [encode,Finset.card_union_of_disjoint hdu,Finset.card_map,Finset.card_map,
    Finset.card_union_of_disjoint hdt,Finset.card_union_of_disjoint hds,
    Finset.card_sdiff_of_subset hT,hA,hS]
  have hc:=Finset.card_le_card hT
  omega

theorem tags_card (m r s : Nat) :
    (tags m r s).card=Nat.choose m r*Nat.choose (m-r) s*2^s := by
  classical
  rw [tags,Finset.card_sigma]
  have H : ∀ A∈(Finset.univ : Finset (Fin m)).powersetCard r,
       (((Finset.univ \ A).powersetCard s).sigma fun S=>S.powerset).card =
        Nat.choose (m-r) s*2^s := by
    intro A hA
    have hcA: A.card=r:=(Finset.mem_powersetCard.mp hA).2
    rw [Finset.card_sigma]
    have H2 : ∀ S∈(Finset.univ \ A).powersetCard s, S.powerset.card=2^s := by
      intro S hS
      rw [Finset.card_powerset,(Finset.mem_powersetCard.mp hS).2]
    rw [Finset.sum_congr rfl H2,Finset.sum_const,nsmul_eq_mul,Finset.card_powersetCard,
      Finset.card_sdiff_of_subset (Finset.subset_univ A),Finset.card_univ,Fintype.card_fin,hcA]
    simp
  rw [Finset.sum_congr rfl H,Finset.sum_const,nsmul_eq_mul,Finset.card_powersetCard,
    Finset.card_univ,Fintype.card_fin]
  simp only [Nat.cast_id]
  ring

theorem legalSets_card_lower {m : Nat} (k : Key m) (r s : Nat)
    (hk : 2*r+s=k.val+1) :
    Nat.choose m r*Nat.choose (m-r) s*2^s ≤ (legalSets k r).card := by
  classical
  have hs : (tags m r s).image encode ⊆ legalSets k r := by
    intro B hB
    obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hB
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,?_⟩,?_⟩
    · rw [encode_card z hz,hk]
    · rw [encoded_full,(tag_mem z hz).1]
  have hcard:=Finset.card_le_card hs
  rw [Finset.card_image_of_injOn encode_injOn,tags_card] at hcard
  exact hcard

theorem combinatorial_bound {m : Nat} (k : Key m) (r s : Nat) (hk : 2*r+s=k.val+1)
    (t : Tree m) (hc : Correct k (some r) [] t) (C : Nat)
    (hb : ∀ p, Legal k (some r) p → actualCost p t≤C) :
    (Nat.choose m r*Nat.choose (m-r) s*2^s)*2^k.val≤2^C :=
  (Nat.mul_le_mul_right _ (legalSets_card_lower k r s hk)).trans (legalSets_bound k r t hc C hb)

#print axioms tags_card
#print axioms legalSets_card_lower
#print axioms combinatorial_bound
end MatchingCount.DenseLeaf

