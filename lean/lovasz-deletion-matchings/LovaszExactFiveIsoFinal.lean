import LovaszExactFiveSlotIso
import LovaszThirteenDistinctCandidate
import LovaszDenseThirteenFinal
namespace LovaszMin.ExactFiveGrowth
open Classical BasisCatalog FourSmallGeneral FourGenericContractionGeometry
  FourGenericContractionDegree ThirteenDistinctCandidate
noncomputable section

def realizationEquiv {n:Nat} {g:Graph n} {q:Fin 4→Fin n} {C:Config} (R:Realization g q C) :
    {s:Slot // Active C s} ≃ Fin n :=
  Equiv.ofBijective (fun s=>R.loc s.val)
    ⟨fun s v h=>Subtype.ext (R.active_inj _ _ s.property v.property h),
      fun w=>by obtain ⟨s,hs,he⟩:=R.complete w;exact ⟨⟨s,hs⟩,he⟩⟩

def realizationIso {n N:Nat} {g:Graph n} {h:Graph N} {q:Fin 4→Fin n} {r:Fin 4→Fin N} {C:Config}
    (R:Realization g q C) (S:Realization h r C) : decode g ≃g decode h where
  toEquiv := (realizationEquiv R).symm.trans (realizationEquiv S)
  map_rel_iff' := by
    intro a b
    let x: {s:Slot // Active C s}:=(realizationEquiv R).symm a
    let y: {s:Slot // Active C s}:=(realizationEquiv R).symm b
    have hx:realizationEquiv R x=a := (realizationEquiv R).apply_symm_apply a
    have hy:realizationEquiv R y=b := (realizationEquiv R).apply_symm_apply b
    rw [←hx,←hy]
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
    change h.adj (S.loc x.val) (S.loc y.val)=true ↔ g.adj (R.loc x.val) (R.loc y.val)=true
    exact (S.edges _ _ x.property y.property).trans (R.edges _ _ x.property y.property).symm

theorem realization_iso_roots {n N:Nat} {g:Graph n} {h:Graph N} {q:Fin 4→Fin n} {r:Fin 4→Fin N} {C:Config}
    (R:Realization g q C) (S:Realization h r C) (i:Fin 4) :
    realizationIso R S (q i)=r i := by
  have hr:realizationEquiv R ⟨rootRole C i,root_active C i⟩=q i := R.roots i
  have hs:realizationEquiv S ⟨rootRole C i,root_active C i⟩=r i := S.roots i
  change realizationEquiv S ((realizationEquiv R).symm (q i))=r i
  rw [←hr,Equiv.symm_apply_apply,hs]

/-- The three concrete previously verified nonisomorphic witnesses cover
all three canonical configurations, by finite injection/surjection.
This avoids any new witness search or graph isomorphism computation. -/
theorem all_three_labelled (g:Graph 13) (q:Fin 4→Fin 13)
    (ha:AdmissibleT g (marksQ q)) (hm:MinimalT g (marksQ q)) (hh:(High g).card=5) :
    ∃ (k:Fin 3) (p:Fin 4≃Fin 4) (e:decode g ≃g decode (graphAt k)),
      ∀ i,e (q i)=rootAt k (p i) := by
  have witness (j:Fin 3) :
      ∃ (k:Fin 3) (t:Fin 4≃Fin 4),Nonempty (Realization (graphAt j) (rootAt j∘t) (standard k)) :=
    sharp13_canonical_realization (graphAt j) (rootAt j) (admissible j) (minimal j) (high_count_true j)
  let f : Fin 3→Fin 3 := fun j=>Classical.choose (witness j)
  have hF (j:Fin 3) := Classical.choose_spec (witness j)
  have hfinj : Function.Injective f := by
    intro i j hij
    obtain ⟨p,⟨R⟩⟩:=hF i
    obtain ⟨t,⟨S⟩⟩:=hF j
    have Ri : Realization (graphAt i) (rootAt i∘p) (standard (f j)) := by
      change Realization (graphAt i) (rootAt i∘p) (standard (f i)) at R
      rw [←hij];exact R
    by_contra hne
    exact pairwise_noniso i j hne ⟨realizationIso Ri S⟩
  obtain ⟨k,t,⟨R⟩⟩ := sharp13_canonical_realization g q ha hm hh
  obtain ⟨j,hj⟩ := Finite.surjective_of_injective hfinj k
  obtain ⟨p,⟨S⟩⟩ := hF j
  have Sj : Realization (graphAt j) (rootAt j∘p) (standard k) := by
    change Realization (graphAt j) (rootAt j∘p) (standard (f j)) at S
    rw [←hj];exact S
  refine ⟨j,t.symm.trans p,realizationIso R Sj,?_⟩
  intro i
  have h := realization_iso_roots R Sj (t.symm i)
  simpa using h

#print axioms realizationIso
#print axioms realization_iso_roots
#print axioms all_three_labelled
end
end LovaszMin.ExactFiveGrowth
