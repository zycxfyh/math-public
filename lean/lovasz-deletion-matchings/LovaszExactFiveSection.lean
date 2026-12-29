import LovaszExactFiveModel
namespace LovaszMin.ExactFiveGrowth
open Classical BasisCatalog FourSmallGeneral FourGenericPrune FourGenericContractionGeometry
  FourGenericContractionDegree FourGenericContractionMatching FourGenericLowReduction
noncomputable section
variable {n : Nat} {g : Graph n} {q : Fin 4→Fin n} {u a b : Fin n}

/-- A section keeps all exterior vertices and chooses one endpoint to
replace the contracted representative. -/
def sectionVal (P : CleanMid g q u a b) (c : Fin n) (x : CutV u b) : Fin n :=
  if x.val=a then c else x.val

theorem section_away (P : CleanMid g q u a b) (c : Fin n) (hc : c=a∨c=b)
    (x : CutV u b) : sectionVal P c x≠u := by
  unfold sectionVal
  split <;> rename_i h
  · rcases hc with rfl|rfl
    · exact P.au
    · exact P.bu
  · exact x.property.1

theorem section_project (P : CleanMid g q u a b) (c : Fin n) (hc:c=a∨c=b)
    (x : CutV u b) :
    project P.au P.ab ⟨sectionVal P c x,section_away P c hc x⟩=x := by
  apply Subtype.ext
  rw [project_val]
  by_cases h:x.val=a
  · rcases hc with rfl|rfl <;> simp [sectionVal,h,P.ab]
  · simp [sectionVal,h,x.property.2]

theorem section_inj (P : CleanMid g q u a b) (c : Fin n) (hc:c=a∨c=b) :
    Function.Injective (sectionVal P c) := by
  intro x y h
  have hh : (⟨sectionVal P c x,section_away P c hc x⟩ : Away u) =
      ⟨sectionVal P c y,section_away P c hc y⟩ := Subtype.ext h
  have e := congrArg (project P.au P.ab) hh
  rw [section_project P c hc x,section_project P c hc y] at e
  exact e

theorem section_rep (P : CleanMid g q u a b) (c : Fin n) :
    sectionVal P c (fuseRep P.au P.ab)=c := by simp [sectionVal,fuseRep]

theorem section_missing (P : CleanMid g q u a b) (c d : Fin n) (hc : c=a∧d=b∨c=b∧d=a)
    (x : CutV u b) : sectionVal P c x≠d := by
  by_cases h:x.val=a
  · rcases hc with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [sectionVal,h,P.ab,P.ab.symm]
  · rcases hc with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [sectionVal,h,x.property.2]

theorem section_complete (P : CleanMid g q u a b) (c d : Fin n) (hc : c=a∧d=b∨c=b∧d=a)
    (v : Fin n) (hu : v≠u) (hd:v≠d) : ∃ x:CutV u b,sectionVal P c x=v := by
  by_cases h:v=c
  · exact ⟨fuseRep P.au P.ab,(section_rep P c).trans h.symm⟩
  · have ha : v≠a := by rcases hc with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> assumption
    have hb : v≠b := by rcases hc with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> assumption
    exact ⟨⟨v,hu,hb⟩,by simp [sectionVal,ha]⟩

theorem section_mid_adj (P : CleanMid g q u a b) (c d : Fin n) (hc:c=a∧d=b∨c=b∧d=a)
    (x : CutV u b) :
    g.adj u (sectionVal P c x)=true ↔ x=fuseRep P.au P.ab := by
  rw [P.mid.2]
  by_cases h:x.val=a
  · have H : x=fuseRep P.au P.ab := Subtype.ext h
    rw [H,section_rep]
    rcases hc with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp
  · have H : x≠fuseRep P.au P.ab := fun e=>h (congrArg Subtype.val e)
    simp [sectionVal,h,x.property.2,H]

theorem section_arm_adj (P : CleanMid g q u a b) (c d : Fin n)
    (hc:c=a∧d=b∨c=b∧d=a) (hd:degree g d=1)
    (x y : CutV u b) :
    g.adj (sectionVal P c x) (sectionVal P c y)=true ↔ (fusedGraph g P.au P.ab).Adj x y := by
  have hdu : g.adj d u=true := by
    rcases hc with ⟨_,h⟩|⟨_,h⟩
    · rw [h]; exact adj_symm ((P.mid.2 b).mpr (Or.inr rfl))
    · rw [h]; exact adj_symm ((P.mid.2 a).mpr (Or.inl rfl))
  have leaf := degree_one_exact hd hdu
  by_cases hx:x.val=a <;> by_cases hy:y.val=a
  · have hxy : x=y := Subtype.ext (hx.trans hy.symm)
    subst y
    simp [g.loopless]
  · have Hx : x=fuseRep P.au P.ab := Subtype.ext hx
    subst x
    rw [quotient_center_iff P y hy,section_rep]
    rcases hc with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · simp [sectionVal,hy,leaf,y.property.1]
    · simp [sectionVal,hy,leaf,y.property.1,or_comm]
  · have Hy : y=fuseRep P.au P.ab := Subtype.ext hy
    subst y
    rw [g.symm, (fusedGraph g P.au P.ab).adj_comm,quotient_center_iff P x hx,section_rep]
    rcases hc with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · simp [sectionVal,hx,leaf,x.property.1]
    · simp [sectionVal,hx,leaf,x.property.1,or_comm]
  · simpa only [sectionVal,if_neg hx,if_neg hy] using (quotient_external_iff P x y hx hy).symm

#print axioms section_project
#print axioms section_inj
#print axioms section_complete
#print axioms section_mid_adj
#print axioms section_arm_adj
end
end LovaszMin.ExactFiveGrowth
