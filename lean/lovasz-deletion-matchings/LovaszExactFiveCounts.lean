import LovaszExactFiveModelFinal
namespace LovaszMin.ExactFiveGrowth
open Classical BasisCatalog FourSmallGeneral FourGenericPrune FourGenericContractionGeometry
noncomputable section

def activeSet (C:Config) : Finset Slot := Finset.univ.filter (Active C)
def arms (C:Config) : Finset (Fin 4) := Finset.univ.filter (fun i=>C.arm i=true)
def sides (C:Config) : Finset (Fin 4) := Finset.univ.filter (fun i=>C.side i=true)

theorem active_card_realized {n:Nat} {g:Graph n} {q:Fin 4→Fin n} {C:Config} (R:Realization g q C) :
    (activeSet C).card=n := by
  have inj : Set.InjOn R.loc (↑(activeSet C):Set Slot) := by
    intro s hs t ht h
    exact R.active_inj _ _ (Finset.mem_filter.mp (Finset.mem_coe.mp hs)).2
      (Finset.mem_filter.mp (Finset.mem_coe.mp ht)).2 h
  have him : (activeSet C).image R.loc=Finset.univ := by
    ext v
    simp only [Finset.mem_image,Finset.mem_univ,iff_true]
    obtain ⟨s,hs,he⟩ := R.complete v
    exact ⟨s,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hs⟩,he⟩
  have h := Finset.card_image_of_injOn inj
  rw [him] at h
  simpa using h.symm

/-- The slot count is a sum of a center and four independent arm flags.
This small Boolean identity, not a graph census, is kernel-decided. -/
def activeBool (arm : Fin 4→Bool) (split : Bool) (s:Slot) : Bool :=
  match s with
  | .inl j => (j==0) || split
  | .inr (i,j) => (j==0) || arm i

theorem slot_count_small_aux :
    ∀ a b c d split : Bool,
      (Finset.univ.filter (fun s:Slot=>activeBool ![a,b,c,d] split s=true)).card =
      5+2*(Finset.univ.filter (fun i=> (![a,b,c,d] : Fin 4→Bool) i=true)).card+
      (if split then 2 else 0) := by decide

theorem active_card_formula (C:Config) :
    (activeSet C).card=5+2*(arms C).card+(if C.split then 2 else 0) := by
  have eq : activeSet C = Finset.univ.filter (fun s:Slot=>activeBool C.arm C.split s=true) := by
    ext s
    simp only [activeSet,Finset.mem_filter,Finset.mem_univ,true_and]
    rcases s with j|⟨i,j⟩ <;> simp [activeBool,Active]
  rw [eq]
  unfold arms
  have h : C.arm=![C.arm 0,C.arm 1,C.arm 2,C.arm 3] := by
    funext i;fin_cases i <;> rfl
  rw [h]
  exact slot_count_small_aux _ _ _ _ _

theorem sharp13_arm_count {g:Graph 13} {q:Fin 4→Fin 13} {C:Config} (R:Realization g q C) :
    (C.split=false ∧ (arms C).card=4) ∨ (C.split=true ∧ (arms C).card=3) := by
  have h := (active_card_realized R).symm.trans (active_card_formula C)
  cases he:C.split <;> simp [he] at h
  · exact Or.inl ⟨rfl,by omega⟩
  · exact Or.inr ⟨rfl,by omega⟩

theorem split_side_count {n:Nat} {g:Graph n} {q:Fin 4→Fin n} {C:Config}
    (R:Realization g q C) (hs:C.split=true) : (sides C).card=2 := by
  have centerActive : ∀ j,Active C (center j) := by intro j;right;exact hs
  have outerActive : ∀ i,Active C (outer i) := fun _=>Or.inl rfl
  let S := (sides C).image (fun i=>R.loc (outer i))
  have hn : R.loc (center 1)∉S := by
    intro h
    obtain ⟨i,_,he⟩ := Finset.mem_image.mp h
    have hh := R.active_inj _ _ (outerActive i) (centerActive 1) he
    simp [outer,center] at hh
  have edge0 (s:Slot) : ModelEdge C (center 0) s ↔ s=center 1∨∃ i,s=outer i ∧ C.side i=true := by
    rcases s with j|⟨i,k⟩
    · simp [ModelEdge,directed,center,outer,hs]
    · cases h:C.side i <;> simp [ModelEdge,directed,center,outer,centerRole,hs,h]
  have eq : Finset.univ.filter (fun w=>g.adj (R.loc (center 0)) w=true) = insert (R.loc (center 1)) S := by
    ext w
    obtain ⟨s,hact,he⟩ := R.complete w
    rw [←he,Finset.mem_filter,R.edges _ _ (centerActive 0) hact,edge0]
    simp only [Finset.mem_univ,true_and,Finset.mem_insert]
    change (s=center 1 ∨ ∃ i,s=outer i ∧ C.side i=true) ↔
      (R.loc s=R.loc (center 1) ∨ R.loc s∈(sides C).image (fun i=>R.loc (outer i)))
    rw [Finset.mem_image]
    constructor
    · rintro (rfl|⟨i,rfl,h⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,rfl⟩
    · rintro (h|⟨i,hi,h⟩)
      · exact Or.inl (R.active_inj _ _ hact (centerActive 1) h)
      · exact Or.inr ⟨i,R.active_inj _ _ hact (outerActive i) h.symm,(Finset.mem_filter.mp hi).2⟩
  have him : S.card=(sides C).card := Finset.card_image_of_injective _ (by
    intro i j h
    have H:=R.active_inj _ _ (outerActive i) (outerActive j) h
    simpa [outer] using H)
  have d := R.degrees (center 0) (centerActive 0)
  rw [FourSmall.degree_eq_filter_card,eq,Finset.card_insert_of_notMem hn,him] at d
  simp [modelDegree,center,hs] at d
  omega

#print axioms active_card_realized
#print axioms slot_count_small_aux
#print axioms sharp13_arm_count
#print axioms split_side_count
end
end LovaszMin.ExactFiveGrowth
