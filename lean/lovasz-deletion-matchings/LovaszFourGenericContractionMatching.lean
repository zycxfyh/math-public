import LovaszFourGenericContractionGeometry

/- The quotient has exactly the original four deletion tests, with
root collisions allowed. A tested matching pairs u to one endpoint;
its retained complement maps to the quotient. Conversely a matching
of the fused site exposes precisely one of its old endpoints, chosen
by its actual old exterior edge, or by the original deleted root.
- Concrete NativePairing transport and the existing cut/lift theorems
  establish both directions; no unproven matching conservation axiom. -/
namespace LovaszMin.FourGenericContractionMatching
open FourGenericContractionGeometry BasisCatalog Classical
noncomputable section
variable {n : Nat} {q : Fin 4 → Fin n}

theorem decode_perfect {g : Graph n} {r : Fin n}
    (hp : NativePerfect (decode g) {r}) : Perfect g (some r) := by
  have h := (pairing_transport (Equiv.refl (Fin n)) (decode g) {r} (some r)
    (by intro w; simp [eq_comm])).mp hp
  simpa [encode_decode] using h

/-- Exact native pairing transport along an actual equivalence; the
condition is required only for selected edges, not for every graph edge. -/
theorem pairing_map {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {q : V} {R : V→V→Prop} (e : V≃W) (hR : NativePairing G {q} R)
    (keep : ∀ x y, R x y → H.Adj (e x) (e y)) :
    NativePairing H {e q} (fun s t=>R (e.symm s) (e.symm t)) := by
  refine ⟨?_,?_,?_⟩
  · intro s t h
    exact hR.1 _ _ h
  · intro s t h
    have hst := hR.2.1 _ _ h
    refine ⟨?_,?_,?_⟩
    · intro hs
      apply hst.1
      simpa using congrArg e.symm (Finset.mem_singleton.mp hs)
    · intro ht
      apply hst.2.1
      simpa using congrArg e.symm (Finset.mem_singleton.mp ht)
    · simpa using keep _ _ h
  · intro s hs
    have hq : e.symm s∉({q}:Finset V) := by
      intro he
      apply hs
      simpa using congrArg e (Finset.mem_singleton.mp he)
    obtain ⟨t,ht,huniq⟩ := hR.2.2 _ hq
    refine ⟨e t,by simpa using ht,?_⟩
    intro w hw
    have he := huniq (e.symm w) hw
    simpa using congrArg e he

/-- Preserve b, remove a. The swap represents this actual retained
subtype using the same quotient labels as preserving a and removing b. -/
def swapCut {g : Graph n} {u a b : (Fin n)} (P : CleanMid g q u a b) : CutV u a ≃ CutV u b where
  toFun x := project P.au P.ab ⟨x.val,x.property.1⟩
  invFun y := project P.bu P.ab.symm ⟨y.val,y.property.1⟩
  left_inv x := by
    apply Subtype.ext
    change (project P.bu P.ab.symm ⟨(project P.au P.ab ⟨x.val,x.property.1⟩).val,_⟩).val=x.val
    simp only [project_val]
    by_cases h:x.val=b <;> simp [h,x.property.2,P.ab]
  right_inv y := by
    apply Subtype.ext
    change (project P.au P.ab ⟨(project P.bu P.ab.symm ⟨y.val,y.property.1⟩).val,_⟩).val=y.val
    simp only [project_val]
    by_cases h:y.val=a <;> simp [h,y.property.2,P.ab.symm]

@[simp] theorem swapCut_val {g : Graph n} {u a b : (Fin n)} (P : CleanMid g q u a b) (x : CutV u a) :
    (swapCut P x).val = if x.val=b then a else x.val := project_val _ _ _

@[simp] theorem swapCut_symm_val {g : Graph n} {u a b : (Fin n)} (P : CleanMid g q u a b) (x : CutV u b) :
    ((swapCut P).symm x).val = if x.val=a then b else x.val := project_val _ _ _

theorem projectedRoot_kept {g : Graph n} {u a b : (Fin n)} (P : CleanMid g q u a b) (i : (Fin 4))
    (hb : q i≠b) : projectedRoot P i=⟨q i,(P.hu i).symm,hb⟩ := by
  apply Subtype.ext
  simp [projectedRoot,hb]

theorem projectedRoot_swapped {g : Graph n} {u a b : (Fin n)} (P : CleanMid g q u a b) (i : (Fin 4))
    (ha : q i≠a) : swapCut P ⟨q i,(P.hu i).symm,ha⟩=projectedRoot P i := rfl

theorem projectedRoot_eq_rep_iff {g : Graph n} {u a b : (Fin n)} (P : CleanMid g q u a b) (i : (Fin 4)) :
    projectedRoot P i=fuseRep P.au P.ab ↔ q i=a∨q i=b := project_eq_rep_iff _ _ _

theorem project_preimage_off_rep {u a b : (Fin n)} (hau : a≠u) (hab : a≠b)
    {x : Away u} {s : CutV u b} (h : project hau hab x=s) (hn : s≠fuseRep hau hab) :
    x.val=s.val := by
  have hs : project hau hab x = project hau hab (⟨s.val,s.property.1⟩:Away u) := by simpa using h
  have hx := project_inj_off_rep hau hab hs (by rwa [h])
  exact congrArg Subtype.val hx

/-- Every fused edge is either a retained old edge or the image of an
old edge at b. The off-representative endpoint has a unique old label. -/
theorem fused_adj_cases {g : Graph n} {u a b : (Fin n)} (P : CleanMid g q u a b)
    {s t : CutV u b} (h : (fusedGraph g P.au P.ab).Adj s t) :
    g.adj s.val t.val=true ∨ (s=fuseRep P.au P.ab ∧ g.adj b t.val=true) ∨
      (t=fuseRep P.au P.ab ∧ g.adj s.val b=true) := by
  obtain ⟨hst,x,y,hx,hy,he⟩ := h
  by_cases hs : s=fuseRep P.au P.ab
  · have htn : t≠fuseRep P.au P.ab := fun h=>hst (hs.trans h.symm)
    have ey := project_preimage_off_rep P.au P.ab hy htn
    rcases (project_eq_rep_iff P.au P.ab x).mp (hx.trans hs) with ex|ex
    · exact Or.inl (by simpa [ex,ey,hs,fuseRep] using he)
    · exact Or.inr (Or.inl ⟨hs,by simpa [ex,ey] using he⟩)
  · have ex := project_preimage_off_rep P.au P.ab hx hs
    by_cases ht : t=fuseRep P.au P.ab
    · rcases (project_eq_rep_iff P.au P.ab y).mp (hy.trans ht) with ey|ey
      · exact Or.inl (by simpa [ex,ey,ht,fuseRep] using he)
      · exact Or.inr (Or.inr ⟨ht,by simpa [ex,ey] using he⟩)
    · have ey := project_preimage_off_rep P.au P.ab hy ht
      exact Or.inl (by simpa [ex,ey] using he)

theorem fused_matching_forward {g : Graph n} {u a b : (Fin n)} (P : CleanMid g q u a b)
    (i : (Fin 4)) (h : Perfect g (marksQ q i)) :
    NativePerfect (fusedGraph g P.au P.ab) {projectedRoot P i} := by
  obtain ⟨m,hM⟩ := h
  have hret : marksQ q i≠some u := fun h=>P.hu i (Option.some.inj h).symm
  rcases (P.mid.2 _).mp (hM.2 u hret).2.2 with hma|hmb
  · have hqa : q i≠a := by
      intro e
      exact (hM.2 u hret).1 (by simp [marksQ,e,hma])
    obtain ⟨R,hR⟩ := cut_matched_pair (P.hu i).symm hqa P.au.symm hM hma
      (mate_symm hM P.au.symm hma) (cutGraph g u a) (fun _ _ h=>h)
    refine ⟨fun s t=>R ((swapCut P).symm s) ((swapCut P).symm t),?_⟩
    rw [←projectedRoot_swapped P i hqa]
    apply pairing_map (swapCut P) hR
    intro s t hst
    exact projected_external_edge P ((hR.2.1 _ _ hst).2.2)
  · have hqb : q i≠b := by
      intro e
      exact (hM.2 u hret).1 (by simp [marksQ,e,hmb])
    rw [projectedRoot_kept P i hqb]
    apply cut_matched_pair (P.hu i).symm hqb P.bu.symm hM hmb (mate_symm hM P.bu.symm hmb)
    intro s t hst
    have h := projected_external_edge P (x:=⟨s.val,s.property.1⟩) (y:=⟨t.val,t.property.1⟩) hst
    simpa only [project_kept] using h

/-- Lift from a fused-site matching whose representative is exposed
at old endpoint a, or whose representative is deleted as old root a.
This is not a choice of arbitrary original edge: every selected edge
incident to the representative must be an actual a-edge. -/
theorem lift_keep_a {g : Graph n} {u a b : (Fin n)} (P : CleanMid g q u a b)
    (i : (Fin 4)) (hqb : q i≠b) {R : CutV u b→CutV u b→Prop}
    (hR : NativePairing (fusedGraph g P.au P.ab) {projectedRoot P i} R)
    (hrep : ∀ t, R (fuseRep P.au P.ab) t → g.adj a t.val=true) : Perfect g (marksQ q i) := by
  have keep (s t : CutV u b) (hst : R s t) : g.adj s.val t.val=true := by
    by_cases hs:s=fuseRep P.au P.ab
    · simpa [hs,fuseRep] using hrep t (hs ▸ hst)
    by_cases ht:t=fuseRep P.au P.ab
    · simpa [ht,fuseRep] using adj_symm (hrep s (ht ▸ hR.1 _ _ hst))
    rcases fused_adj_cases P ((hR.2.1 _ _ hst).2.2) with h|⟨h,_⟩|⟨h,_⟩
    · exact h
    · exact False.elim (hs h)
    · exact False.elim (ht h)
  have hR' : NativePairing (fusedGraph g P.au P.ab) {⟨q i,(P.hu i).symm,hqb⟩} R := by
    simpa only [projectedRoot_kept P i hqb] using hR
  exact decode_perfect (forward_add_pair hR' ((P.mid.2 b).mpr (Or.inr rfl)) keep)

/-- Symmetric lift where old b is exposed, or deleted as old root b. -/
theorem lift_keep_b {g : Graph n} {u a b : (Fin n)} (P : CleanMid g q u a b)
    (i : (Fin 4)) (hqa : q i≠a) {R : CutV u b→CutV u b→Prop}
    (hR : NativePairing (fusedGraph g P.au P.ab) {projectedRoot P i} R)
    (hrep : ∀ t, R (fuseRep P.au P.ab) t → g.adj b t.val=true) : Perfect g (marksQ q i) := by
  let e := swapCut P
  have keep (s t : CutV u b) (hst : R s t) :
      (cutGraph g u a).Adj (e.symm s) (e.symm t) := by
    have hne : s≠t := ((hR.2.1 _ _ hst).2.2).1
    change g.adj (e.symm s).val (e.symm t).val=true
    by_cases hs:s=fuseRep P.au P.ab
    · have ht:t≠fuseRep P.au P.ab := fun h=>hne (hs.trans h.symm)
      have htv : t.val≠a := fun h=>ht (Subtype.ext h)
      simpa [e,hs,fuseRep,htv] using hrep t (hs ▸ hst)
    by_cases ht:t=fuseRep P.au P.ab
    · have hsv : s.val≠a := fun h=>hs (Subtype.ext h)
      simpa [e,ht,fuseRep,hsv] using adj_symm (hrep s (ht ▸ hR.1 _ _ hst))
    have hsv : s.val≠a := fun h=>hs (Subtype.ext h)
    have htv : t.val≠a := fun h=>ht (Subtype.ext h)
    rcases fused_adj_cases P ((hR.2.1 _ _ hst).2.2) with h|⟨h,_⟩|⟨h,_⟩
    · simpa [e,hsv,htv] using h
    · exact False.elim (hs h)
    · exact False.elim (ht h)
  have hR' := pairing_map e.symm hR keep
  have hroot : e.symm (projectedRoot P i)=⟨q i,(P.hu i).symm,hqa⟩ := by
    rw [←projectedRoot_swapped P i hqa]
    exact e.symm_apply_apply _
  rw [hroot] at hR'
  obtain ⟨S,hS⟩ : NativePerfect (cutGraph g u a) {⟨q i,(P.hu i).symm,hqa⟩} := ⟨_,hR'⟩
  exact decode_perfect (forward_add_pair hS ((P.mid.2 a).mpr (Or.inl rfl)) (fun s t h=> (hS.2.1 _ _ h).2.2))

/-- No missing cases when the old tested root is one of the fused
endpoints. Otherwise the representative has precisely one mate, and
its actual old edge chooses which endpoint remains exposed. -/
theorem fused_matching_backward {g : Graph n} {u a b : (Fin n)} (P : CleanMid g q u a b)
    (i : (Fin 4)) (h : NativePerfect (fusedGraph g P.au P.ab) {projectedRoot P i}) :
    Perfect g (marksQ q i) := by
  obtain ⟨R,hR⟩ := h
  by_cases hqa:q i=a
  · apply lift_keep_a P i (hqa ▸ P.ab) hR
    intro t ht
    exact False.elim ((hR.2.1 _ _ ht).1
      (Finset.mem_singleton.mpr ((projectedRoot_eq_rep_iff P i).mpr (Or.inl hqa)).symm))
  by_cases hqb:q i=b
  · apply lift_keep_b P i hqa hR
    intro t ht
    exact False.elim ((hR.2.1 _ _ ht).1
      (Finset.mem_singleton.mpr ((projectedRoot_eq_rep_iff P i).mpr (Or.inr hqb)).symm))
  have hn : fuseRep P.au P.ab∉({projectedRoot P i}:Finset (CutV u b)) := by
    intro h
    rcases (projectedRoot_eq_rep_iff P i).mp (Finset.mem_singleton.mp h).symm with h|h
    · exact hqa h
    · exact hqb h
  obtain ⟨t,ht,huniq⟩ := hR.2.2 _ hn
  have hne : t≠fuseRep P.au P.ab := ((hR.2.1 _ _ ht).2.2).1.symm
  rcases fused_adj_cases P ((hR.2.1 _ _ ht).2.2) with h|⟨_,h⟩|⟨h,_⟩
  · apply lift_keep_a P i hqb hR
    intro v hv
    simpa [huniq _ hv,fuseRep] using h
  · apply lift_keep_b P i hqa hR
    intro v hv
    simpa [huniq _ hv] using h
  · exact False.elim (hne h)

theorem fused_matching_iff {g : Graph n} {u a b : (Fin n)} (P : CleanMid g q u a b) (i : (Fin 4)) :
    NativePerfect (fusedGraph g P.au P.ab) {projectedRoot P i} ↔ Perfect g (marksQ q i) :=
  ⟨fused_matching_backward P i, fused_matching_forward P i⟩

theorem fused_minimal {g : Graph n} {u a b : (Fin n)} (P : CleanMid g q u a b)
    (hm : MinimalT g (marksQ q)) :
    ∀ s t : CutV u b,(fusedGraph g P.au P.ab).Adj s t→
      ∃ i : (Fin 4),¬NativePerfect (nativeRemove (fusedGraph g P.au P.ab) s t) {projectedRoot P i} := by
  intro s t h
  obtain ⟨_,x,y,hx,hy,he⟩ := h
  obtain ⟨i,hi⟩ := hm x.val y.val he
  refine ⟨i,?_⟩
  intro h
  let P' := P.removeExternal x y
  have hh : NativePerfect (fusedGraph (removeEdge g x.val y.val) P'.au P'.ab)
      {projectedRoot P' i} := by
    change NativePerfect (fusedGraph (removeEdge g x.val y.val) P.au P.ab) {projectedRoot P i}
    rw [←fused_remove_external P x y he,hx,hy]
    exact h
  exact hi (fused_matching_backward P' i hh)

#print axioms pairing_map
#print axioms fused_matching_forward
#print axioms lift_keep_a
#print axioms lift_keep_b
#print axioms fused_matching_backward
#print axioms fused_matching_iff
#print axioms fused_minimal
end
end LovaszMin.FourGenericContractionMatching
