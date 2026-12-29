import LovaszExactFiveBowtie
namespace LovaszMin.ExactFiveGrowth
open Classical BasisCatalog FourSmallGeneral FourGenericPrune FourGenericContractionGeometry
  FourGenericContractionDegree FourGenericContractionMatching FourGenericLowReduction
noncomputable section
variable {n : Nat} {g : Graph n} {q : Fin 4→Fin n} {u a b : Fin n}

theorem quotient_external_iff (P : CleanMid g q u a b) (x y : CutV u b)
    (hx : x.val≠a) (hy : y.val≠a) :
    (fusedGraph g P.au P.ab).Adj x y ↔ g.adj x.val y.val=true := by
  constructor
  · rintro ⟨_,s,t,hs,ht,he⟩
    have ex : project P.au P.ab s≠fuseRep P.au P.ab := by
      rw [hs];exact fun h=>hx (congrArg Subtype.val h)
    have ey : project P.au P.ab t≠fuseRep P.au P.ab := by
      rw [ht];exact fun h=>hy (congrArg Subtype.val h)
    have Hs := project_inj_off_rep P.au P.ab
      (hs.trans (project_kept P.au P.ab x).symm) ex
    have Ht := project_inj_off_rep P.au P.ab
      (ht.trans (project_kept P.au P.ab y).symm) ey
    simpa [Hs,Ht] using he
  · intro he
    have H := projected_external_edge P (x:=⟨x.val,x.property.1⟩)
      (y:=⟨y.val,y.property.1⟩) he
    simpa only [project_kept] using H

theorem quotient_center_iff (P : CleanMid g q u a b) (x : CutV u b) (hx : x.val≠a) :
    (fusedGraph g P.au P.ab).Adj (fuseRep P.au P.ab) x ↔
      g.adj a x.val=true ∨ g.adj b x.val=true := by
  constructor
  · rintro ⟨_,s,t,hs,ht,he⟩
    have ey : project P.au P.ab t≠fuseRep P.au P.ab := by
      rw [ht];exact fun h=>hx (congrArg Subtype.val h)
    have Ht := project_inj_off_rep P.au P.ab
      (ht.trans (project_kept P.au P.ab x).symm) ey
    rcases (project_eq_rep_iff P.au P.ab s).mp hs with Hs|Hs
    · exact Or.inl (by simpa [Hs,Ht] using he)
    · exact Or.inr (by simpa [Hs,Ht] using he)
  · rintro (he|he)
    · have H := projected_external_edge P (x:=⟨a,P.au⟩)
        (y:=⟨x.val,x.property.1⟩) he
      have hproj := (project_eq_rep_iff P.au P.ab ⟨a,P.au⟩).mpr (Or.inl rfl)
      simpa only [hproj,project_kept] using H
    · have H := projected_external_edge P (x:=⟨b,P.bu⟩)
        (y:=⟨x.val,x.property.1⟩) he
      have hproj := (project_eq_rep_iff P.au P.ab ⟨b,P.bu⟩).mpr (Or.inr rfl)
      simpa only [hproj,project_kept] using H

theorem quotient_center_unique (P : CleanMid g q u a b) (x : CutV u b) :
    ¬(g.adj a x.val=true ∧ g.adj b x.val=true) :=
  fun h=>P.noCommon x.val x.property.1 h.1 h.2

theorem degree_one_exact {v w : Fin n} (h : degree g v=1) (he : g.adj v w=true) :
    ∀ x,g.adj v x=true ↔ x=w := by
  obtain ⟨y,hy⟩ := degree_one_has_leaf h
  have e := (hy w).mp he
  subst y
  exact hy

theorem projected_root_val_off (P : CleanMid g q u a b) (i : Fin 4) (x : CutV u b)
    (hx : x.val≠a) (h : projectedRoot P i=x) : q i=x.val := by
  have e := congrArg Subtype.val h
  change (project P.au P.ab (⟨q i,(P.hu i).symm⟩ : Away u)).val=x.val at e
  rw [project_val] at e
  split at e
  · exact False.elim (hx e.symm)
  · exact e

/-- A split of the unique degree-four center has exactly two exterior
neighbors per new center. This cardinality is on the genuine old graph. -/
theorem split_neighbors_two (P : CleanMid g q u a b)
    (h : degree g a=3) :
    ((Finset.univ.filter (fun x:Fin n => g.adj a x=true)).erase u).card=2 := by
  have hu : u∈Finset.univ.filter (fun x:Fin n=>g.adj a x=true) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,adj_symm ((P.mid.2 a).mpr (Or.inl rfl))⟩
  rw [Finset.card_erase_of_mem hu,←FourSmall.degree_eq_filter_card,h]

#print axioms quotient_external_iff
#print axioms quotient_center_iff
#print axioms quotient_center_unique
#print axioms degree_one_exact
#print axioms projected_root_val_off
#print axioms split_neighbors_two
end
end LovaszMin.ExactFiveGrowth
