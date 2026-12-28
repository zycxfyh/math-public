import LovaszFourFiveAudit
import LovaszBasisCoreClosure

namespace LovaszMin.FourSevenThreeRoots
open Classical FourSmallGeneral FourSmall BasisCatalog
noncomputable section

def ThreeRoots {N : Nat} (r : Fin 3→Fin N) : Finset (Fin N) :=
  Finset.univ.image r

theorem root_degree_le_two {N : Nat} {g : Graph N} {r : Fin 3→Fin N}
    (hm : Minimal g (BasisCatalog.marks r)) {ms : Fin 3→Fin N→Fin N}
    (hM : ∀ i,Matching g (some (r i)) (ms i)) (i : Fin 3) :
    degree g (r i)≤2 := by
  have hmt : MinimalT g (BasisCatalog.marks r) := hm
  have hsub : Finset.univ.filter (fun v=>g.adj (r i) v=true) ⊆
      (Finset.univ.erase i).image (fun k=>ms k (r i)) := by
    intro v hv
    have he := (Finset.mem_filter.mp hv).2
    obtain ⟨k,hk⟩ := matched_partner_coverT hmt ms hM _ _ he
    have hn : k≠i := by
      intro h
      subst k
      exact (adj_ne he) (((hM i).1 _ rfl).symm.trans hk)
    exact Finset.mem_image.mpr ⟨k,Finset.mem_erase.mpr ⟨hn,Finset.mem_univ _⟩,hk⟩
  have hc := (Finset.card_le_card hsub).trans Finset.card_image_le
  rw [←degree_eq_filter_card,Finset.card_erase_of_mem (Finset.mem_univ i)] at hc
  simpa using hc

theorem repeated_color_degree_le_two {N : Nat} {g : Graph N} {r : Fin 3→Fin N}
    (hm : Minimal g (BasisCatalog.marks r)) {ms : Fin 3→Fin N→Fin N}
    (hM : ∀ i,Matching g (some (r i)) (ms i))
    {u v : Fin N} {i j : Fin 3} (hne:i≠j) (hi:ms i u=v) (hj:ms j u=v) :
    degree g u≤2 := by
  have hmt : MinimalT g (BasisCatalog.marks r) := hm
  have hsub : Finset.univ.filter (fun w=>g.adj u w=true) ⊆
      (Finset.univ.erase i).image (fun k=>ms k u) := by
    intro w hw
    obtain ⟨k,hk⟩ := matched_partner_coverT hmt ms hM _ _ (Finset.mem_filter.mp hw).2
    by_cases he:k=i
    · subst k
      exact Finset.mem_image.mpr ⟨j,Finset.mem_erase.mpr ⟨hne.symm,Finset.mem_univ _⟩,
        hj.trans (hi.symm.trans hk)⟩
    · exact Finset.mem_image.mpr ⟨k,Finset.mem_erase.mpr ⟨he,Finset.mem_univ _⟩,hk⟩
  have hc := (Finset.card_le_card hsub).trans Finset.card_image_le
  rw [←degree_eq_filter_card,Finset.card_erase_of_mem (Finset.mem_univ i)] at hc
  simpa using hc

theorem three_roots_no_four_high7 {g : Graph 7} {r : Fin 3→Fin 7}
    (hr : Function.Injective r) (hm : Minimal g (BasisCatalog.marks r))
    {ms : Fin 3→Fin 7→Fin 7} (hM : ∀ i,Matching g (some (r i)) (ms i)) :
    (High g).card≤3 := by
  by_contra hn
  have hR : (ThreeRoots r).card=3 := by
    rw [ThreeRoots,Finset.card_image_of_injective _ hr]
    simp
  have hsub : High g ⊆ (ThreeRoots r)ᶜ := by
    intro v hv
    apply Finset.mem_compl.mpr
    intro he
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
    have h := root_degree_le_two hm hM i
    have h' := (Finset.mem_filter.mp hv).2
    omega
  have hc := Finset.card_add_card_compl (ThreeRoots r)
  rw [hR] at hc
  simp only [Fintype.card_fin] at hc
  have heq : High g=(ThreeRoots r)ᶜ :=
    Finset.eq_of_subset_of_card_le hsub (by omega)
  have hs : SingleColor g ms := by
    intro u v he i j hi hj
    by_contra hne
    have huv := adj_ne he
    have hlowu := repeated_color_degree_le_two hm hM hne hi hj
    have hlowv := repeated_color_degree_le_two hm hM hne
      (mate_symm (hM i) huv hi) (mate_symm (hM j) huv hj)
    have hrU : u∈ThreeRoots r := by
      by_contra h
      have hx : u∈High g := by rw [heq];exact Finset.mem_compl.mpr h
      have hd := (Finset.mem_filter.mp hx).2
      omega
    have hrV : v∈ThreeRoots r := by
      by_contra h
      have hx : v∈High g := by rw [heq];exact Finset.mem_compl.mpr h
      have hd := (Finset.mem_filter.mp hx).2
      omega
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hrU
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hrV
    have hab : a≠b := fun h=>huv (congrArg r h)
    have ha (k : Fin 3) (hk : ms k (r a)=r b) : k≠a := by
      intro h
      subst k
      exact huv (((hM a).1 _ rfl).symm.trans hk)
    have hb (k : Fin 3) (hk : ms k (r a)=r b) : k≠b := by
      intro h
      subst k
      exact huv.symm (((hM b).1 _ rfl).symm.trans (mate_symm (hM b) huv hk))
    have fin3rule : ∀ a b i j : Fin 3,a≠b→i≠a→i≠b→j≠a→j≠b→i=j := by decide +kernel
    exact hne (fin3rule a b i j hab (ha i hi) (hb i hi) (ha j hj) (hb j hj))
  have h := core_shape_unrestricted hm hM hs
  omega

theorem four_roots_injective_high7 {g : Graph 7} {q : Fin 4→Fin 7}
    (ha : ∀ i,Perfect g (some (q i))) (hm : MinimalT g (some∘q))
    (hh : 4≤(High g).card) : Function.Injective q := by
  intro i j he
  by_contra hne
  have hR := rootset_card_lt_of_repeat hne he
  have hmany : 3≤(RootSet q).card := by
    obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0<(High g).card by omega)
    exact ((Finset.mem_filter.mp hv).2).trans (degree_le_rootset ha hm v)
  let e := Finset.equivFinOfCardEq (show (RootSet q).card=3 by omega)
  let r : Fin 3→Fin 7 := fun k=>(e.symm k).val
  have hr : Function.Injective r := fun _ _ h=>e.symm.injective (Subtype.ext h)
  have hel (k : Fin 3) : r k∈RootSet q := (e.symm k).property
  have ha3 (k : Fin 3) : Perfect g (some (r k)) := by
    obtain ⟨l,_,hl⟩ := Finset.mem_image.mp (hel k)
    rw [←hl]
    exact ha l
  have hm3 : Minimal g (BasisCatalog.marks r) := by
    intro u v hed
    obtain ⟨l,hl⟩ := hm u v hed
    let x : RootSet q := ⟨q l,Finset.mem_image.mpr ⟨l,Finset.mem_univ _,rfl⟩⟩
    refine ⟨e x,?_⟩
    simpa [BasisCatalog.marks,r,x] using hl
  let ms : Fin 3→Fin 7→Fin 7 := fun k=>Classical.choose (ha3 k)
  have hM : ∀ k,Matching g (some (r k)) (ms k) := fun k=>Classical.choose_spec (ha3 k)
  have h := three_roots_no_four_high7 hr hm3 hM
  omega

#print axioms three_roots_no_four_high7
#print axioms four_roots_injective_high7
end
end LovaszMin.FourSevenThreeRoots
