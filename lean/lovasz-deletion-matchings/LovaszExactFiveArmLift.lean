import LovaszExactFiveArmSlots
namespace LovaszMin.ExactFiveGrowth
open Classical BasisCatalog FourSmallGeneral FourGenericPrune FourGenericContractionGeometry
  FourGenericContractionDegree FourGenericContractionMatching FourGenericLowReduction
noncomputable section
variable {n N : Nat} {g : Graph n} {q : Fin 4→Fin n} {u a b : Fin n}

/-- Reverse either orientation of the genuine marked-leaf contraction.
The old representative is a previously unextended outer root.
No new arm can be added at a center, midpoint, or already extended tip. -/
theorem lift_arm (P : CleanMid g q u a b) (e : CutV u b ≃ Fin N)
    (C : Config) (R : Realization (encode e (fusedGraph g P.au P.ab)) (e∘projectedRoot P) C)
    (c d : Fin n) (hc : c=a∧d=b∨c=b∧d=a) (hd : degree g d=1) (hc3:degree g c=3)
    (hmarked : d∈RootSet q) :
    ∃ i, C.arm i=false ∧ Nonempty (Realization g q (addArm C i)) := by
  have hch : c=a∨c=b := hc.elim (fun h=>Or.inl h.1) (fun h=>Or.inr h.1)
  have hdu : d≠u := by rcases hc with ⟨_,h⟩|⟨_,h⟩ <;> rw [h] <;> first | exact P.bu | exact P.au
  have hdc : d≠c := by rcases hc with ⟨h1,h2⟩|⟨h1,h2⟩ <;> rw [h1,h2] <;> first | exact P.ab.symm | exact P.ab
  obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hmarked
  let K := fusedGraph g P.au P.ab
  let z := e∘projectedRoot P
  let rep := fuseRep P.au P.ab
  have hri : projectedRoot P i=rep := by
    apply (project_eq_rep_iff _ _ _).mpr
    change q i=a∨q i=b
    rw [hi]
    exact hc.elim (fun h=>Or.inr h.2) (fun h=>Or.inl h.2)
  have deg (x : CutV u b) : degree (encode e K) (e x)=K.degree x := by
    simpa [nativeDegree_eq_mathlib] using degree_transport e K x
  have repdeg : K.degree rep=2 := by
    have hs:=representative_degree_exact P
    change K.degree rep + 2 = _ at hs
    rcases hc with ⟨h1,h2⟩|⟨h1,h2⟩ <;> rw [h1] at hc3 <;> rw [h2] at hd <;> omega
  have hr2 : modelDegree C (rootRole C i)=2 := by
    rw [←R.degrees _ (root_active C i),R.roots]
    change degree (encode e K) (e (projectedRoot P i))=2
    rw [hri,deg,repdeg]
  have hai := root_degree_two_role C i hr2
  have rootrole : rootRole C i=outer i := by simp [rootRole,hai]
  let x : Slot→CutV u b := fun s=>e.symm (R.loc s)
  have xrep : x (outer i)=rep := by
    change e.symm (R.loc (outer i))=rep
    rw [←rootrole,R.roots]
    change e.symm (e (projectedRoot P i))=rep
    simpa using hri
  have xi (s t : Slot) (hs:Active C s) (ht:Active C t) (h:x s=x t) : s=t :=
    R.active_inj s t hs ht (e.symm.injective h)
  have xr (s:Slot) (hs:Active C s) : x s=rep ↔ s=outer i := by
    exact ⟨fun h=>xi _ _ hs (Or.inl rfl) (h.trans xrep.symm),fun h=>h ▸ xrep⟩
  let C' := addArm C i
  let old : Slot→Fin n := fun s=>sectionVal P c (x s)
  let loc : Slot→Fin n := fun s=>if s=middle i then u else if s=tip i then d else old s
  have oldloc (s:Slot) (hs:Active C s) : loc s=old s := by
    have h1:s≠middle i := fun h=>old_not_mid C i hai (h ▸ hs)
    have h2:s≠tip i := fun h=>old_not_tip C i hai (h ▸ hs)
    simp [loc,h1,h2]
  have ml : loc (middle i)=u := by simp [loc]
  have tl : loc (tip i)=d := by simp [loc,middle,tip]
  have oi : old (outer i)=c := by change sectionVal P c (x (outer i))=c;rw [xrep,section_rep]
  have xo (s:Slot) : old s≠u := section_away P c hch _
  have xd (s:Slot) : old s≠d := section_missing P c d hc _
  have oldinj (s t:Slot) (hs:Active C s) (ht:Active C t) (h:old s=old t) : s=t :=
    xi _ _ hs ht (section_inj P c hch h)
  have inj : ∀ s t,Active C' s → Active C' t → loc s=loc t → s=t := by
    intro s t hs ht he
    rcases (arm_active C i s).mp hs with hs|rfl|rfl <;>
      rcases (arm_active C i t).mp ht with ht|rfl|rfl
    · exact oldinj _ _ hs ht (by simpa [oldloc _ hs,oldloc _ ht] using he)
    · exact False.elim (xo s (by simpa [oldloc _ hs,ml] using he))
    · exact False.elim (xd s (by simpa [oldloc _ hs,tl] using he))
    · exact False.elim (xo t (by simpa [oldloc _ ht,ml] using he.symm))
    · rfl
    · exact False.elim (hdu.symm (by simpa [ml,tl] using he))
    · exact False.elim (xd t (by simpa [oldloc _ ht,tl] using he.symm))
    · exact False.elim (hdu (by simpa [ml,tl] using he))
    · rfl
  have comp : ∀ v,∃ s,Active C' s∧loc s=v := by
    intro v
    by_cases hv:v=u
    · exact ⟨middle i,(arm_active C i _).mpr (Or.inr (Or.inl rfl)),ml.trans hv.symm⟩
    by_cases hd':v=d
    · exact ⟨tip i,(arm_active C i _).mpr (Or.inr (Or.inr rfl)),tl.trans hd'.symm⟩
    obtain ⟨w,hw⟩ := section_complete P c d hc v hv hd'
    obtain ⟨s,hs,he⟩ := R.complete (e w)
    have ex:x s=w := by change e.symm (R.loc s)=w;rw [he,e.symm_apply_apply]
    exact ⟨s,(arm_active C i _).mpr (Or.inl hs),(oldloc s hs).trans (by
      change sectionVal P c (x s)=v;rw [ex,hw])⟩
  have edOld (s t:Slot) (hs:Active C s) (ht:Active C t) :
      g.adj (loc s) (loc t)=true ↔ ModelEdge C' s t := by
    rw [oldloc s hs,oldloc t ht]
    change g.adj (sectionVal P c (x s)) (sectionVal P c (x t))=true ↔ _
    rw [section_arm_adj P c d hc hd,arm_old_edges C i hai s t hs ht]
    exact (encode_adj e K _ _).symm.trans (R.edges s t hs ht)
  have edMid (s:Slot) (hs:Active C s) :
      g.adj (loc (middle i)) (loc s)=true ↔ ModelEdge C' (middle i) s := by
    rw [ml,oldloc s hs,arm_mid_old C i hai s hs]
    exact (section_mid_adj P c d hc (x s)).trans (xr s hs)
  have hduE : g.adj d u=true := by
    rcases hc with ⟨_,h⟩|⟨_,h⟩
    · rw [h];exact adj_symm ((P.mid.2 b).mpr (Or.inr rfl))
    · rw [h];exact adj_symm ((P.mid.2 a).mpr (Or.inl rfl))
  have edTip (s:Slot) (hs:Active C s) :
      g.adj (loc (tip i)) (loc s)=true ↔ ModelEdge C' (tip i) s := by
    rw [tl,oldloc s hs,degree_one_exact hd hduE,iff_false_intro (xo s)]
    exact (iff_false_intro (arm_tip_old C i hai s hs)).symm
  obtain ⟨mt,mm,tt⟩ := arm_new_edges C i
  have emt : g.adj (loc (middle i)) (loc (tip i))=true ↔ ModelEdge C' (middle i) (tip i) := by
    rw [ml,tl];exact iff_of_true (adj_symm hduE) mt
  have emm : g.adj (loc (middle i)) (loc (middle i))=true ↔ ModelEdge C' (middle i) (middle i) := by
    simp [g.loopless]; exact mm
  have ett : g.adj (loc (tip i)) (loc (tip i))=true ↔ ModelEdge C' (tip i) (tip i) := by
    simp [g.loopless]; exact tt
  have sym (s t:Slot) : ModelEdge C' s t ↔ ModelEdge C' t s := by
    unfold ModelEdge;exact or_comm
  have ed : ∀ s t,Active C' s → Active C' t → (g.adj (loc s) (loc t)=true ↔ ModelEdge C' s t) := by
    intro s t hs ht
    rcases (arm_active C i s).mp hs with hs|rfl|rfl <;>
      rcases (arm_active C i t).mp ht with ht|rfl|rfl
    · exact edOld _ _ hs ht
    · rw [g.symm,sym];exact edMid _ hs
    · rw [g.symm,sym];exact edTip _ hs
    · exact edMid _ ht
    · exact emm
    · exact emt
    · exact edTip _ ht
    · rw [g.symm,sym];exact emt
    · exact ett
  have roots (j:Fin 4) : loc (rootRole C' j)=q j := by
    by_cases hj:j=i
    · subst j
      simp [rootRole,C',addArm,tl,hi]
    · rw [arm_root_same C hj,oldloc _ (root_active C j)]
      have hx: x (rootRole C j)=projectedRoot P j := by
        change e.symm (R.loc (rootRole C j))=_
        rw [R.roots];exact e.symm_apply_apply _
      have hn : x (rootRole C j)≠rep := by
        intro h
        have e' := (xr _ (root_active C j)).mp h
        exact hj (root_role_inj C (e'.trans rootrole.symm))
      have hval : (x (rootRole C j)).val≠a := fun h=>hn (Subtype.ext h)
      change sectionVal P c (x (rootRole C j))=q j
      simp only [sectionVal,if_neg hval]
      exact (projected_root_val_off P j _ hval hx.symm).symm
  have degrees (s:Slot) (hs:Active C' s) : degree g (loc s)=modelDegree C' s := by
    rcases (arm_active C i s).mp hs with hs|rfl|rfl
    · rw [oldloc _ hs,arm_old_degree C i hai s hs]
      by_cases h:s=outer i
      · subst s;rw [oi,if_pos rfl];exact hc3
      · rw [if_neg h]
        have hn:(x s).val≠a := fun he=>h ((xr s hs).mp (Subtype.ext he))
        change degree g (sectionVal P c (x s))=_
        simp only [sectionVal,if_neg hn]
        rw [external_degree_exact P (x s) hn,←deg]
        change degree (encode e K) (e (e.symm (R.loc s)))=_
        rw [e.apply_symm_apply,R.degrees _ hs]
    · rw [ml]
      have he : Finset.univ.filter (fun w=>g.adj u w=true) = {a,b} := by
        ext w; simp [P.mid.2 w]
      rw [FourSmall.degree_eq_filter_card,he,Finset.card_insert_of_notMem (by simp [P.ab]),
        Finset.card_singleton]
      rfl
    · rw [tl,hd];rfl
  exact ⟨i,hai,⟨⟨loc,inj,comp,ed,roots,degrees⟩⟩⟩
#print axioms lift_arm
end
end LovaszMin.ExactFiveGrowth
