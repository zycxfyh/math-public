import LovaszExactFiveSplitSlots
namespace LovaszMin.ExactFiveGrowth
open Classical BasisCatalog FourSmallGeneral FourGenericPrune FourGenericContractionGeometry
  FourGenericContractionDegree FourGenericContractionMatching FourGenericLowReduction
noncomputable section
variable {n N : Nat} {g : Graph n} {q : Fin 4→Fin n} {u a b : Fin n}

theorem lift_split (P : CleanMid g q u a b) (e : CutV u b ≃ Fin N)
    (C : Config) (R : Realization (encode e (fusedGraph g P.au P.ab)) (e∘projectedRoot P) C)
    (ha : degree g a=3) (hb : degree g b=3) (hna:a∉RootSet q) (hnb:b∉RootSet q) :
    C.split=false ∧ ∃ side, Nonempty (Realization g q (splitCenter C side)) := by
  let K := fusedGraph g P.au P.ab
  let rep := fuseRep P.au P.ab
  have repdeg : K.degree rep=4 := by
    have h:=representative_degree_exact P
    change K.degree rep+2=_ at h
    omega
  have deg (x : CutV u b) : degree (encode e K) (e x)=K.degree x := by
    simpa [nativeDegree_eq_mathlib] using degree_transport e K x
  obtain ⟨s,hs,he⟩ := R.complete (e rep)
  have hdeg : modelDegree C s=4 := by rw [←R.degrees s hs,he,deg,repdeg]
  obtain ⟨hsp,hs0⟩ := degree_four_role C s hs hdeg
  subst s
  let x : Slot→CutV u b := fun s=>e.symm (R.loc s)
  have xrep : x (center 0)=rep := by change e.symm (R.loc (center 0))=rep;rw [he,e.symm_apply_apply]
  have xi (s t:Slot) (hs:Active C s) (ht:Active C t) (H:x s=x t) : s=t :=
    R.active_inj _ _ hs ht (e.symm.injective H)
  have xr (s:Slot) (hs:Active C s) : x s=rep ↔ s=center 0 :=
    ⟨fun h=>xi _ _ hs (Or.inl rfl) (h.trans xrep.symm),fun h=>h ▸ xrep⟩
  let old : Slot→Fin n := fun s=>(x s).val
  let side : Fin 4→Bool := fun i=>g.adj a (old (outer i))
  let C' := splitCenter C side
  let loc : Slot→Fin n := fun s=>if s=center 1 then u else if s=center 2 then b else old s
  have oldloc (s:Slot) (hs:Active C s) : loc s=old s := by
    have h1:s≠center 1 := fun h=>(old_not_center C hsp).1 (h ▸ hs)
    have h2:s≠center 2 := fun h=>(old_not_center C hsp).2 (h ▸ hs)
    simp [loc,h1,h2]
  have ml : loc (center 1)=u := by simp [loc]
  have bl : loc (center 2)=b := by simp [loc,center]
  have ca : old (center 0)=a := by change (x (center 0)).val=a;rw [xrep];rfl
  have la : loc (center 0)=a := (oldloc (center 0) (show Active C (center 0) from Or.inl rfl)).trans ca
  have xo (s:Slot) : old s≠u := (x s).property.1
  have xb (s:Slot) : old s≠b := (x s).property.2
  have oldinj (s t:Slot) (hs:Active C s) (ht:Active C t) (h:old s=old t) : s=t :=
    xi _ _ hs ht (Subtype.ext h)
  have inj : ∀ s t,Active C' s → Active C' t → loc s=loc t → s=t := by
    intro s t hs ht h
    rcases (split_active C side s).mp hs with hs|rfl|rfl <;>
      rcases (split_active C side t).mp ht with ht|rfl|rfl
    · exact oldinj _ _ hs ht (by simpa [oldloc _ hs,oldloc _ ht] using h)
    · exact False.elim (xo s (by simpa [oldloc _ hs,ml] using h))
    · exact False.elim (xb s (by simpa [oldloc _ hs,bl] using h))
    · exact False.elim (xo t (by simpa [oldloc _ ht,ml] using h.symm))
    · rfl
    · exact False.elim (P.bu.symm (by simpa [ml,bl] using h))
    · exact False.elim (xb t (by simpa [oldloc _ ht,bl] using h.symm))
    · exact False.elim (P.bu (by simpa [ml,bl] using h))
    · rfl
  have comp : ∀ v,∃ s,Active C' s∧loc s=v := by
    intro v
    by_cases hv:v=u
    · exact ⟨center 1,(split_active C side _).mpr (Or.inr (Or.inl rfl)),ml.trans hv.symm⟩
    by_cases hb':v=b
    · exact ⟨center 2,(split_active C side _).mpr (Or.inr (Or.inr rfl)),bl.trans hb'.symm⟩
    let w:CutV u b:=⟨v,hv,hb'⟩
    obtain ⟨s,hs,he⟩ := R.complete (e w)
    have ex:x s=w := by change e.symm (R.loc s)=w;rw [he,e.symm_apply_apply]
    exact ⟨s,(split_active C side _).mpr (Or.inl hs),(oldloc s hs).trans
      (congrArg Subtype.val ex)⟩
  have quotientOld (s t:Slot) (hs:Active C s) (ht:Active C t) :
      K.Adj (x s) (x t) ↔ ModelEdge C s t :=
    (encode_adj e K _ _).symm.trans (R.edges s t hs ht)
  have off (s:Slot) (hs:Active C s) (h:s≠center 0) : (x s).val≠a :=
    fun he=>h ((xr s hs).mp (Subtype.ext he))
  have edOuter (s t:Slot) (hs:Active C s) (ht:Active C t) (h1:s≠center 0) (h2:t≠center 0) :
      g.adj (loc s) (loc t)=true ↔ ModelEdge C' s t := by
    rw [oldloc _ hs,oldloc _ ht,split_noncenter_edges C side hsp _ _ hs ht h1 h2]
    exact (quotient_external_iff P _ _ (off s hs h1) (off t ht h2)).symm.trans (quotientOld s t hs ht)
  have oldRep (s:Slot) (hs:Active C s) (hn:s≠center 0) :
      (g.adj a (old s)=true∨g.adj b (old s)=true) ↔ ∃ i,s=outer i := by
    rw [←quotient_center_iff P (x s) (off s hs hn)]
    change K.Adj rep (x s) ↔ _
    rw [←xrep,quotientOld (center 0) _ (Or.inl rfl) hs]
    exact old_center_edges C hsp s hs
  have edA (s:Slot) (hs:Active C s) :
      g.adj (loc (center 0)) (loc s)=true ↔ ModelEdge C' (center 0) s := by
    rw [la,oldloc _ hs,(split_center_edges C side hsp s hs).1]
    by_cases hn:s=center 0
    · subst s
      rw [ca,g.loopless]
      simp [center,outer]
    · constructor
      · intro h
        obtain ⟨i,rfl⟩ := (oldRep s hs hn).mp (Or.inl h)
        exact ⟨i,rfl,h⟩
      · rintro ⟨i,rfl,h⟩
        exact h
  have edB (s:Slot) (hs:Active C s) :
      g.adj (loc (center 2)) (loc s)=true ↔ ModelEdge C' (center 2) s := by
    rw [bl,oldloc _ hs,(split_center_edges C side hsp s hs).2.1]
    by_cases hn:s=center 0
    · subst s
      rw [ca]
      have he : g.adj b a≠true := fun h=>P.noAB (adj_symm h)
      simp [he,center,outer]
    · constructor
      · intro h
        obtain ⟨i,rfl⟩ := (oldRep s hs hn).mp (Or.inr h)
        refine ⟨i,rfl,?_⟩
        cases hside:side i
        · rfl
        · exact False.elim (quotient_center_unique P (x (outer i)) ⟨hside,h⟩)
      · rintro ⟨i,rfl,h⟩
        rcases (oldRep (outer i) hs hn).mpr ⟨i,rfl⟩ with e|e
        · change g.adj a (old (outer i))=false at h
          rw [h] at e;contradiction
        · exact e
  have edM (s:Slot) (hs:Active C s) :
      g.adj (loc (center 1)) (loc s)=true ↔ ModelEdge C' (center 1) s := by
    rw [ml,oldloc _ hs,(split_center_edges C side hsp s hs).2.2]
    change g.adj u (x s).val=true ↔ _
    rw [P.mid.2]
    exact ⟨fun h=> (xr s hs).mp (Subtype.ext (h.resolve_right (x s).property.2)),
      fun h=>Or.inl (congrArg Subtype.val ((xr s hs).mpr h))⟩
  have edOld (s t:Slot) (hs:Active C s) (ht:Active C t) :
      g.adj (loc s) (loc t)=true ↔ ModelEdge C' s t := by
    by_cases h:s=center 0
    · subst s;exact edA _ ht
    by_cases h':t=center 0
    · subst t;rw [g.symm];exact (edA _ hs).trans (by unfold ModelEdge;exact or_comm)
    exact edOuter _ _ hs ht h h'
  obtain ⟨mt,mm,tt⟩ := split_new_edges C side
  have emt : g.adj (loc (center 1)) (loc (center 2))=true ↔ ModelEdge C' (center 1) (center 2) := by
    rw [ml,bl];exact iff_of_true ((P.mid.2 b).mpr (Or.inr rfl)) mt
  have emm : g.adj (loc (center 1)) (loc (center 1))=true ↔ ModelEdge C' (center 1) (center 1) := by
    simp [g.loopless];exact mm
  have ett : g.adj (loc (center 2)) (loc (center 2))=true ↔ ModelEdge C' (center 2) (center 2) := by
    simp [g.loopless];exact tt
  have sym (s t:Slot) : ModelEdge C' s t ↔ ModelEdge C' t s := by unfold ModelEdge;exact or_comm
  have ed : ∀ s t,Active C' s → Active C' t → (g.adj (loc s) (loc t)=true ↔ ModelEdge C' s t) := by
    intro s t hs ht
    rcases (split_active C side s).mp hs with hs|rfl|rfl <;>
      rcases (split_active C side t).mp ht with ht|rfl|rfl
    · exact edOld _ _ hs ht
    · rw [g.symm,sym];exact edM _ hs
    · rw [g.symm,sym];exact edB _ hs
    · exact edM _ ht
    · exact emm
    · exact emt
    · exact edB _ ht
    · rw [g.symm,sym];exact emt
    · exact ett
  have roots (i:Fin 4) : loc (rootRole C' i)=q i := by
    change loc (rootRole C i)=q i
    rw [oldloc _ (root_active C i)]
    have h : x (rootRole C i)=projectedRoot P i := by
      change e.symm (R.loc (rootRole C i))=_
      rw [R.roots];exact e.symm_apply_apply _
    have hn : rootRole C i≠center 0 := by cases he:C.arm i <;> simp [rootRole,he,center,tip,outer]
    exact (projected_root_val_off P i _ (off _ (root_active C i) hn) h.symm).symm
  have degrees (s:Slot) (hs:Active C' s) : degree g (loc s)=modelDegree C' s := by
    rcases (split_active C side s).mp hs with hs|rfl|rfl
    · rw [oldloc _ hs,split_old_degree C side hsp s hs]
      by_cases h:s=center 0
      · subst s;rw [ca,if_pos rfl];exact ha
      · rw [if_neg h];change degree g (x s).val=_
        rw [external_degree_exact P (x s) (off s hs h),←deg]
        change degree (encode e K) (e (e.symm (R.loc s)))=_
        rw [e.apply_symm_apply,R.degrees _ hs]
    · rw [ml]
      have he : Finset.univ.filter (fun w=>g.adj u w=true) = {a,b} := by
        ext w; simp [P.mid.2 w]
      rw [FourSmall.degree_eq_filter_card,he,Finset.card_insert_of_notMem (by simp [P.ab]),
        Finset.card_singleton]
      rfl
    · rw [bl,hb];rfl
  exact ⟨hsp,side,⟨⟨loc,inj,comp,ed,roots,degrees⟩⟩⟩
#print axioms lift_split
end
end LovaszMin.ExactFiveGrowth
