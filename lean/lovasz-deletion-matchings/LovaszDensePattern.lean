import LovaszDenseFourCycle
import LovaszBasisInverse

namespace LovaszMin.DenseColour
open Classical BasisCatalog MateEdgeCount FourSmallGeneral
noncomputable section

/-- Consecutive edges of an actual simple four-cycle cannot receive
the same forced colour, since one test has exactly one mate per vertex. -/
theorem cycle_colours {g:Graph 13} {q:I→V} {M:I→V→V} (H:Coloured g q M)
    {i:I} (hi:i≠0) (v:Fin 4→V) (hv:Function.Injective v)
    (hres:Finset.univ.image v=residual g q M i)
    (had:∀ j,g.adj (v j) (v (j+1))=true) :
    ∃ c:Fin 4→I,LovaszDenseCycleTypes.proper i c ∧
      ∀ j,s(v j,v (j+1))∈F g q M (c j) := by
  let c (j:Fin 4):I:=Classical.choose (force_label H (had j)).exists
  have hc (j:Fin 4):s(v j,v (j+1))∈F g q M (c j):=
    Classical.choose_spec (force_label H (had j)).exists
  have hne : ∀ (a:Fin 4),a≠a+1 := by decide
  have hne2 : ∀ (a:Fin 4),a≠a+2 := by decide
  have hstep (j:Fin 4):c j≠c (j+1) := by
    intro he
    have h1:s(v (j+1),v j)∈F g q M (c (j+1)):=by rw [Sym2.eq_swap,←he]; exact hc j
    have h2:=hc (j+1)
    have hn:=force_mate H (fun h=>hne j (hv h.symm)) h1
    have hn' := force_mate H (fun h=>hne (j+1) (hv h)) h2
    have hh:=hv (hn.symm.trans hn')
    exact hne2 j (by simpa [add_assoc] using hh)
  have hforbid (j:Fin 4):c j≠i := by
    intro he
    have hr:v j∈residual g q M i:=by
      rw [←hres]
      exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩
    exact (residual_iff.mp hr).2 (present_iff.mpr ⟨v (j+1),he ▸ hc j⟩)
  have hzero (j k:Fin 4) (hj:c j=0) (hk:c k=0):j=k := by
    by_contra hjk
    have hk1:k≠j+1:=fun h=>hstep j (hj.trans (h ▸ hk).symm)
    have hj1:j≠k+1:=fun h=>hstep k (hk.trans (h ▸ hj).symm)
    have hquad:∀ (j k:Fin 4),j≠k→k≠j+1→j≠k+1→k=j+2:=by decide
    have heq:=hquad j k hjk hk1 hj1
    subst k
    -- use the finite exact opposition lemma without any graph search
    have hopp:∀ (j:Fin 4),j≠j+1∧j≠j+2∧j≠j+3∧
        j+1≠j+2∧j+1≠j+3∧j+2≠j+3:=by decide
    have hplus:∀ (j:Fin 4),j+2+1=j+3∧j+3+1=j∧j+1+1=j+2:=by decide
    have h1: s(v j,v (j+1))∈F g q M 0:=hj ▸ hc j
    have h2: s(v (j+3),v (j+2))∈F g q M 0:=by
      rw [Sym2.eq_swap,←(hplus j).1]
      exact hk ▸ hc (j+2)
    have hm1:=force_mate H (fun h=>(hopp j).1 (hv h)) h1
    have hm2:=force_mate H (fun h=>(hopp j).2.2.2.2.2 (hv h.symm)) h2
    have hea:g.adj (v j) (v (j+3))=true:=by
      rw [g.symm]
      have hE:=had (j+3)
      rwa [(hplus j).2.1] at hE
    have heb:g.adj (v (j+1)) (v (j+2))=true:=by rw [←(hplus j).2.2]; exact had (j+1)
    obtain ⟨p,hp,he⟩:=four_switch (H.valid 0)
      (fun h=>(hopp j).1 (hv h)) (fun h=>(hopp j).2.2.1 (hv h))
      (fun h=>(hopp j).2.1 (hv h)) (fun h=>(hopp j).2.2.2.2.1 (hv h))
      (fun h=>(hopp j).2.2.2.1 (hv h)) (fun h=>(hopp j).2.2.2.2.2 (hv h.symm))
      hm1 hm2 hea heb
    have hh:=H.unique_zero p hp
    rw [hh,hm1] at he
    exact (hopp j).2.2.2.2.1 (hv he)
  refine ⟨c,⟨hforbid,hstep,?_⟩,hc⟩
  apply Finset.card_le_one.mpr
  intro j hj k hk
  exact hzero j k ((Finset.mem_filter.mp hj).2) ((Finset.mem_filter.mp hk).2)

/-- Canonical cycle patterns, after a dihedral permutation of the
actual vertex coordinates. The edge reversal shifts vertex labels by
one; this distinction is required for the normalized stub order. -/
theorem canonical_cycle {g:Graph 13} {q:I→V} {M:I→V→V} (H:Coloured g q M)
    (i:I) (hi:i≠0) :
    ∃ v:Fin 4→V,Function.Injective v∧Finset.univ.image v=residual g q M i∧
      ∃ c:Fin 4→I,(c=LovaszDenseCycleTypes.patternA i∨c=LovaszDenseCycleTypes.patternB i∨c=LovaszDenseCycleTypes.patternC i)∧
        ∀ j,s(v j,v (j+1))∈F g q M (c j) := by
  obtain ⟨v,hv,hres,had⟩:=residual_cycle H hi
  obtain ⟨c,hc,hmem⟩:=cycle_colours H hi v hv hres had
  obtain ⟨r,b,h⟩:=LovaszDenseCycleTypes.only_three_types i hi c hc
  let d (j:Fin 4):Fin 4:=LovaszDenseCycleTypes.dihedral r b j
  let e (j:Fin 4):Fin 4:=if b then d j+1 else d j
  have he:Function.Bijective e := by
    cases b
    · exact LovaszDenseCycleTypes.dihedral_bijective r false
    · exact (show Function.Bijective (fun x:Fin 4=>x+1) by decide).comp
        (LovaszDenseCycleTypes.dihedral_bijective r true)
  have hflip:∀ (r j:Fin 4) (b:Bool),
      (if b then LovaszDenseCycleTypes.dihedral r b j+1 else LovaszDenseCycleTypes.dihedral r b j)=
       (if b then LovaszDenseCycleTypes.dihedral r b j+1 else LovaszDenseCycleTypes.dihedral r b j) ∧
      (if b then LovaszDenseCycleTypes.dihedral r b (j+1)+1 else LovaszDenseCycleTypes.dihedral r b (j+1))=
       (if b then LovaszDenseCycleTypes.dihedral r b j else LovaszDenseCycleTypes.dihedral r b j+1) := by decide
  refine ⟨v∘e,hv.comp he.1,?_,c∘d,?_,?_⟩
  · rw [←Finset.image_image,Finset.image_univ_of_surjective he.2,hres]
  · rcases h with h|h|h
    · exact Or.inl (funext h)
    · exact Or.inr (Or.inl (funext h))
    · exact Or.inr (Or.inr (funext h))
  · intro j
    change s(v (e j),v (e (j+1)))∈F g q M (c (d j))
    have he' := (hflip r j b).2
    change e (j+1)=(if b then d j else d j+1) at he'
    rw [he']
    cases b
    · exact hmem (d j)
    · change s(v (d j+1),v (d j))∈F g q M (c (d j))
      rw [Sym2.eq_swap]
      exact hmem (d j)

#print axioms cycle_colours
#print axioms canonical_cycle
end
end LovaszMin.DenseColour
