import LovaszOrderedRootGeometry
namespace LovaszMin.OrderedRoot
open Classical FourSmallGeneral ExactFiveGrowth FourGenericContractionDegree
noncomputable section

variable {n:Nat} {g:Graph n} {q:Fin 4→Fin n} {C:Config}

def RootAuto (g:Graph n) (q:Fin 4→Fin n) (t:Fin 4≃Fin 4) : Prop :=
  ∃ f:LovaszMin.decode g ≃g LovaszMin.decode g,∀ i,f (q i)=q (t i)

theorem auto_arm (R:Realization g q C) (t:Fin 4≃Fin 4)
    (f:LovaszMin.decode g ≃g LovaszMin.decode g)
    (hf:∀ i,f (q i)=q (t i)) (i:Fin 4) : C.arm (t i)=C.arm i := by
  have H := f.degree_eq (q i)
  rw [hf i,←degree_decode_generic,←degree_decode_generic,
    ←R.roots i,←R.roots (t i),R.degrees _ (root_active C i),R.degrees _ (root_active C (t i)),
    root_degree,root_degree] at H
  cases h:C.arm i <;> cases h':C.arm (t i) <;> simp_all

theorem auto_outer (R:Realization g q C) (t:Fin 4≃Fin 4)
    (f:LovaszMin.decode g ≃g LovaszMin.decode g)
    (hf:∀ i,f (q i)=q (t i)) (i:Fin 4) :
    f (R.loc (outer i))=R.loc (outer (t i)) := by
  have h := auto_arm R t f hf i
  by_cases h0:C.arm i=true
  · have h1:C.arm (t i)=true := h.trans h0
    have ht : f (R.loc (tip i))=R.loc (tip (t i)) := by
      simpa [rootRole,h0,h1] using (show f (R.loc (rootRole C i))=R.loc (rootRole C (t i)) by rw [R.roots,R.roots,hf])
    obtain ⟨s,hs,he⟩:=R.complete (f (R.loc (middle i)))
    have e0 : g.adj (R.loc (tip i)) (R.loc (middle i))=true :=
      (R.edges (tip i) (middle i) (Or.inr h0) (Or.inr h0)).mpr ((tip_neighbor C i h0 _).mpr rfl)
    have e1 : g.adj (R.loc (tip (t i))) (R.loc s)=true := by
      have e := f.map_adj_iff.mpr e0
      change g.adj (f (R.loc (tip i))) (f (R.loc (middle i)))=true at e
      rwa [ht,←he] at e
    have H := (tip_neighbor C (t i) h1 s).mp ((R.edges (tip (t i)) s (Or.inr h1) hs).mp e1)
    subst s
    obtain ⟨v,hv,he'⟩:=R.complete (f (R.loc (outer i)))
    have e0 : g.adj (R.loc (middle i)) (R.loc (outer i))=true :=
      (R.edges (middle i) (outer i) (Or.inr h0) (Or.inl rfl)).mpr ((mid_neighbors C i h0 _).mpr (Or.inl rfl))
    have e1 : g.adj (R.loc (middle (t i))) (R.loc v)=true := by
      have ee := f.map_adj_iff.mpr e0
      change g.adj (f (R.loc (middle i))) (f (R.loc (outer i)))=true at ee
      rwa [←he,←he'] at ee
    rcases (mid_neighbors C (t i) h1 v).mp ((R.edges (middle (t i)) v (Or.inr h1) hv).mp e1) with e|e
    · subst v;exact he'.symm
    · subst v
      have H : R.loc (outer i)=R.loc (tip i) := f.injective (he'.symm.trans ht.symm)
      have bad:=R.active_inj (outer i) (tip i) (Or.inl rfl) (Or.inr h0) H
      simp [outer,tip] at bad
  · have h0':C.arm i=false := Bool.eq_false_of_not_eq_true h0
    have h1 := h.trans h0'
    simpa [rootRole,h0',h1] using (show f (R.loc (rootRole C i))=R.loc (rootRole C (t i)) by rw [R.roots,R.roots,hf])

theorem auto_pair (R:Realization g q C) (t:Fin 4≃Fin 4)
    (f:LovaszMin.decode g ≃g LovaszMin.decode g)
    (hf:∀ i,f (q i)=q (t i)) (i:Fin 4) :
    t (C.pair i)=C.pair (t i) := by
  have e : g.adj (R.loc (outer i)) (R.loc (outer (C.pair i)))=true :=
    (R.edges (outer i) (outer (C.pair i)) (Or.inl rfl) (Or.inl rfl)).mpr ((outer_pair C i (C.pair i)).mpr rfl)
  have h := f.map_adj_iff.mpr e
  change g.adj (f (R.loc (outer i))) (f (R.loc (outer (C.pair i))))=true at h
  rw [auto_outer R t f hf i,auto_outer R t f hf (C.pair i)] at h
  exact ((outer_pair C (t i) (t (C.pair i))).mp ((R.edges (outer (t i)) (outer (t (C.pair i))) (Or.inl rfl) (Or.inl rfl)).mp h)).symm

theorem auto_same_side_forward (R:Realization g q C) (t:Fin 4≃Fin 4)
    (f:LovaszMin.decode g ≃g LovaszMin.decode g)
    (hf:∀ i,f (q i)=q (t i)) (hs:C.split=true) (i j:Fin 4)
    (h:C.side i=C.side j) : C.side (t i)=C.side (t j) := by
  by_cases hij:i=j
  · subst j;rfl
  obtain ⟨s,hS,hn,e1,e2⟩ := (common_slot_iff C hs i j hij).mpr h
  obtain ⟨v,hv,he⟩ := R.complete (f (R.loc s))
  have hno : ∀ l,v≠outer l := by
    intro l h
    subst v
    let m:=t.symm l
    have e := auto_outer R t f hf m
    have e' : t m=l := t.apply_symm_apply l
    rw [e'] at e
    have bad : R.loc s=R.loc (outer m) := f.injective (he.symm.trans e.symm)
    exact hn m (R.active_inj s (outer m) hS (Or.inl rfl) bad)
  have adj (l:Fin 4) (h:ModelEdge C (outer l) s) : ModelEdge C (outer (t l)) v := by
    have e := f.map_adj_iff.mpr ((R.edges (outer l) s (Or.inl rfl) hS).mpr h)
    change g.adj (f (R.loc (outer l))) (f (R.loc s))=true at e
    rw [auto_outer R t f hf l,←he] at e
    exact (R.edges (outer (t l)) v (Or.inl rfl) hv).mp e
  exact (common_slot_iff C hs (t i) (t j) (fun h=>hij (t.injective h))).mp
    ⟨v,hv,hno,adj i e1,adj j e2⟩

theorem auto_same_side (R:Realization g q C) (t:Fin 4≃Fin 4)
    (f:LovaszMin.decode g ≃g LovaszMin.decode g)
    (hf:∀ i,f (q i)=q (t i)) (hs:C.split=true) (i j:Fin 4) :
    C.side (t i)=C.side (t j) ↔ C.side i=C.side j := by
  have hf' (i:Fin 4): f.symm (q i)=q (t.symm i) := by
    apply f.injective
    rw [f.apply_symm_apply,hf,t.apply_symm_apply]
  constructor
  · intro h
    have e := auto_same_side_forward R t.symm f.symm hf' hs (t i) (t j) h
    simpa using e
  · exact auto_same_side_forward R t f hf hs i j

def Action (k:Fin 3) (t:Fin 4≃Fin 4) : Prop :=
  (∀ i,t (stdPair i)=stdPair (t i)) ∧
  (k≠0→t 0=0 ∧ ∀ i,(standard k).side (t i)=(standard k).side i)

theorem standard_root_action {k:Fin 3} (R:Realization g q (standard k)) (t:Fin 4≃Fin 4) :
    RootAuto g q t ↔ Action k t := by
  constructor
  · rintro ⟨f,hf⟩
    refine ⟨auto_pair R t f hf,?_⟩
    intro hk
    have h0 := auto_arm R t f hf 0
    have ht0:t 0=0 := by
      change (if k=0 then true else t 0 != 0)=(if k=0 then true else (0:Fin 4) != 0) at h0
      simp [hk] at h0
      exact h0
    refine ⟨ht0,?_⟩
    intro i
    have hs:(standard k).split=true := by simp [standard,bne,hk]
    have h := auto_same_side R t f hf hs i 0
    rw [ht0] at h
    cases e:(standard k).side i <;> cases e':(standard k).side (t i) <;>
      cases e0:(standard k).side 0 <;> simp_all
  · rintro ⟨hp,hs⟩
    have ha (i:Fin 4):(standard k).arm (t i)=(standard k).arm i := by
      by_cases hk:k=0
      · simp [standard,hk]
      · have H: t i=0 ↔ i=0 := by rw [←(hs hk).1,t.injective.eq_iff,(hs hk).1]
        simp [standard,hk,bne]
        by_cases hi:i=0
        · simp [hi,(hs hk).1]
        · have hti:t i≠0:=fun h=>hi (H.mp h)
          simp [hti,hi]
    have hside : (standard k).split=true→∀ i,(standard k).side (t i)=((standard k).side i != false) := by
      intro h i
      have hk:k≠0 := by intro e; subst k;contradiction
      simpa using (hs hk).2 i
    obtain ⟨S⟩ := relabel_realization R t false hp ha rfl hside
    exact ⟨realizationIso R S,fun i=>realization_iso_roots R S i⟩

#print axioms auto_outer
#print axioms auto_pair
#print axioms auto_same_side
#print axioms standard_root_action
end
end LovaszMin.OrderedRoot
