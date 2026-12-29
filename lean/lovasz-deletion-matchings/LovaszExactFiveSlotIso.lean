import LovaszExactFiveNormalize
namespace LovaszMin.ExactFiveGrowth
open Classical BasisCatalog FourSmallGeneral FourGenericContractionGeometry
noncomputable section

def centerPerm (split flip:Bool) : Equiv.Perm (Fin 3) :=
  if split && flip then Equiv.swap 0 2 else Equiv.refl _

def slotPerm (D : Config) (t:Fin 4≃Fin 4) (flip:Bool) : Slot≃Slot :=
  Equiv.sumCongr (centerPerm D.split flip) (Equiv.prodCongr t (Equiv.refl _))

theorem slot_active {C D:Config} (t:Fin 4≃Fin 4) (flip:Bool)
    (ha:∀ i,C.arm (t i)=D.arm i) (hs:C.split=D.split) (s:Slot) :
    Active C (slotPerm D t flip s) ↔ Active D s := by
  rcases s with j|⟨i,j⟩
  · change ((centerPerm D.split flip j=0 ∨ C.split=true) ↔ (j=0∨D.split=true))
    cases h:D.split <;> simp [hs,h,centerPerm]
  · change (j=0∨C.arm (t i)=true) ↔ (j=0∨D.arm i=true)
    rw [ha]

theorem slot_root {C D:Config} (t:Fin 4≃Fin 4) (flip:Bool)
    (ha:∀ i,C.arm (t i)=D.arm i) (i:Fin 4) :
    slotPerm D t flip (rootRole D i)=rootRole C (t i) := by
  cases h:D.arm i <;> simp [slotPerm,rootRole,h,ha,outer,tip]

theorem slot_degree {C D:Config} (t:Fin 4≃Fin 4) (flip:Bool)
    (ha:∀ i,C.arm (t i)=D.arm i) (hs:C.split=D.split) (s:Slot) :
    modelDegree C (slotPerm D t flip s)=modelDegree D s := by
  rcases s with j|⟨i,j⟩
  · change (if C.split then (if centerPerm D.split flip j=1 then 2 else 3) else 4)=_
    cases he:D.split <;> cases hf:flip <;> fin_cases j <;> simp [hs,he,hf,centerPerm,modelDegree,Equiv.swap_apply_def]
  · change (if j=0 then (if C.arm (t i) then 3 else 2) else (if j=1 then 2 else 1))=_
    rw [ha];rfl

theorem slot_edges {C D:Config} (t:Fin 4≃Fin 4) (flip:Bool)
    (hp:∀ i,t (D.pair i)=C.pair (t i)) (ha:∀ i,C.arm (t i)=D.arm i) (hs:C.split=D.split)
    (hside:D.split=true→∀ i,C.side (t i)=(D.side i != flip)) (s v:Slot) :
    ModelEdge C (slotPerm D t flip s) (slotPerm D t flip v) ↔ ModelEdge D s v := by
  rcases s with j|⟨i,j⟩ <;> rcases v with k|⟨r,k⟩
  · change ModelEdge C (center (centerPerm D.split flip j)) (center (centerPerm D.split flip k)) ↔ _
    cases he:D.split <;> cases hf:flip <;> fin_cases j <;> fin_cases k <;>
      simp [ModelEdge,directed,center,centerPerm,hs,he,hf,Equiv.swap_apply_def]
  · change ModelEdge C (center (centerPerm D.split flip j)) (.inr (t r,k)) ↔ _
    by_cases he:D.split=true
    · have H:=hside he r
      cases hf:flip <;> cases hsr:D.side r <;> fin_cases j <;>
        simp [ModelEdge,directed,center,centerRole,centerPerm,hs,he,hf,hsr,H,Equiv.swap_apply_def] at *
    · have h:D.split=false := Bool.eq_false_of_not_eq_true he
      simp [ModelEdge,directed,center,centerRole,centerPerm,hs,h]
  · change ModelEdge C (.inr (t i,j)) (center (centerPerm D.split flip k)) ↔ _
    by_cases he:D.split=true
    · have H:=hside he i
      cases hf:flip <;> cases hsi:D.side i <;> fin_cases k <;>
        simp [ModelEdge,directed,center,centerRole,centerPerm,hs,he,hf,hsi,H,Equiv.swap_apply_def] at *
    · have h:D.split=false := Bool.eq_false_of_not_eq_true he
      simp [ModelEdge,directed,center,centerRole,centerPerm,hs,h]
  · change ModelEdge C (.inr (t i,j)) (.inr (t r,k)) ↔ _
    simp [ModelEdge,directed,←hp,ha]

theorem relabel_realization {n:Nat} {g:Graph n} {q:Fin 4→Fin n} {C D:Config}
    (R:Realization g q C) (t:Fin 4≃Fin 4) (flip:Bool)
    (hp:∀ i,t (D.pair i)=C.pair (t i)) (ha:∀ i,C.arm (t i)=D.arm i) (hs:C.split=D.split)
    (hside:D.split=true→∀ i,C.side (t i)=(D.side i != flip)) :
    Nonempty (Realization g (q∘t) D) := by
  let E := slotPerm D t flip
  have act (s:Slot) : Active C (E s) ↔ Active D s := slot_active t flip ha hs s
  let loc := R.loc∘E
  refine ⟨⟨loc,?_,?_,?_,?_,?_⟩⟩
  · intro s v hs hv h
    exact E.injective (R.active_inj _ _ ((act s).mpr hs) ((act v).mpr hv) h)
  · intro v
    obtain ⟨s,hs,h⟩:=R.complete v
    exact ⟨E.symm s,(act _).mp (by simpa only [E.apply_symm_apply] using hs),
      by change R.loc (E (E.symm s))=v;simpa only [E.apply_symm_apply] using h⟩
  · intro s v hs hv
    exact (R.edges _ _ ((act s).mpr hs) ((act v).mpr hv)).trans
      (slot_edges t flip hp ha ‹C.split=D.split› hside s v)
  · intro i
    change R.loc (E (rootRole D i))=q (t i)
    rw [slot_root t flip ha,R.roots]
  · intro s hs'
    exact (R.degrees _ ((act s).mpr hs')).trans (slot_degree t flip ha hs s)

theorem sharp13_canonical_realization (g:Graph 13) (q:Fin 4→Fin 13)
    (ha:AdmissibleT g (marksQ q)) (hm:MinimalT g (marksQ q))
    (hh:(High g).card=5) :
    ∃ (k:Fin 3) (t:Fin 4≃Fin 4),Nonempty (Realization g (q∘t) (standard k)) := by
  obtain ⟨C,⟨R⟩⟩ := sharp13_realization g q ha hm hh
  obtain ⟨k,t,flip,hp,ha',hs,hside⟩ := canonical_config C (sharp13_arm_count R) (split_side_count R)
  exact ⟨k,t,relabel_realization R t flip hp ha' hs hside⟩

#print axioms slot_active
#print axioms slot_edges
#print axioms relabel_realization
#print axioms sharp13_canonical_realization
end
end LovaszMin.ExactFiveGrowth
