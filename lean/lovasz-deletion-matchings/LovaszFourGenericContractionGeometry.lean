import LovaszFourGenericPrune
import LovaszBasisOriginalOrder

/- Single unmarked 2-valent vertex contraction. The quotient is a
native SimpleGraph on the actual retained subtype CutV u b. Edges
are exactly projected original edges away from u, with self loops
excluded. The preliminary no-triangle/no-common-neighbor lemmas
make every external projected edge have exactly one old preimage. -/
namespace LovaszMin.FourGenericContractionGeometry
open BasisCatalog FourGenericPrune Classical
noncomputable section
variable {n : Nat} {q : Fin 4 → Fin n}

def marksQ (q : Fin 4 → Fin n) : Fin 4 → Option (Fin n) := some ∘ q

structure CleanMid (g : Graph n) (q : Fin 4 → Fin n) (u a b : (Fin n)) : Prop where
  hu : ∀ i,u≠q i
  mid : Mid g u a b
  noAB : g.adj a b≠true
  noCommon : ∀ x : (Fin n), x ≠ u → g.adj a x = true → g.adj b x ≠ true

theorem cleanMid {g : Graph n} (ha : AdmissibleT g (marksQ q)) (hm : MinimalT g (marksQ q))
    {u a b : (Fin n)} (hu : ∀ i,u≠q i) (hd : Mid g u a b) : CleanMid g q u a b :=
  ⟨hu,hd,unmarked_mid_no_triangle ha hm hu hd,
    fun _ hx ex=>unmarked_mid_no_common_neighbor ha hm hu hd hx ex⟩

theorem CleanMid.au {g : Graph n} {u a b : (Fin n)} (P : CleanMid g q u a b) : a≠u :=
  (adj_ne ((P.mid.2 a).mpr (Or.inl rfl))).symm

theorem CleanMid.bu {g : Graph n} {u a b : (Fin n)} (P : CleanMid g q u a b) : b≠u :=
  (adj_ne ((P.mid.2 b).mpr (Or.inr rfl))).symm

theorem CleanMid.ab {g : Graph n} {u a b : (Fin n)} (P : CleanMid g q u a b) : a≠b := P.mid.1

abbrev Away (u : (Fin n)) := {x : (Fin n) // x≠u}

def fuseRep {u a b : (Fin n)} (hau : a≠u) (hab : a≠b) : CutV u b := ⟨a,hau,hab⟩

def project {u a b : (Fin n)} (hau : a≠u) (hab : a≠b) (x : Away u) : CutV u b :=
  if hb : x.val=b then fuseRep hau hab else ⟨x.val,x.property,hb⟩

@[simp] theorem project_val {u a b : (Fin n)} (hau : a≠u) (hab : a≠b) (x : Away u) :
    (project hau hab x).val = if x.val=b then a else x.val := by
  simp [project,fuseRep]; split <;> simp_all

@[simp] theorem project_kept {u a b : (Fin n)} (hau : a≠u) (hab : a≠b) (x : CutV u b) :
    project hau hab (⟨x.val,x.property.1⟩ : Away u)=x := by
  apply Subtype.ext
  simp [x.property.2]

theorem project_eq_rep_iff {u a b : (Fin n)} (hau : a≠u) (hab : a≠b) (x : Away u) :
    project hau hab x=fuseRep hau hab ↔ x.val=a∨x.val=b := by
  rw [Subtype.ext_iff,project_val]
  change (if x.val=b then a else x.val)=a ↔ _
  by_cases h:x.val=b <;> simp [h]

theorem project_inj_off_rep {u a b : (Fin n)} (hau : a≠u) (hab : a≠b) {x y : Away u}
    (h : project hau hab x=project hau hab y)
    (hne : project hau hab x≠fuseRep hau hab) : x=y := by
  have hx : x.val≠b := fun e=>hne ((project_eq_rep_iff hau hab x).mpr (Or.inr e))
  have hy : y.val≠b := fun e=>hne (h.trans ((project_eq_rep_iff hau hab y).mpr (Or.inr e)))
  apply Subtype.ext
  have e:=congrArg Subtype.val h
  simpa [hx,hy] using e

def fusedGraph (g : Graph n) {u a b : (Fin n)} (hau : a≠u) (hab : a≠b) : SimpleGraph (CutV u b) where
  Adj s t := s≠t ∧ ∃ x y : Away u,
    project hau hab x=s ∧ project hau hab y=t ∧ g.adj x.val y.val=true
  symm := ⟨by
    intro s t h
    obtain ⟨hst,x,y,hx,hy,he⟩ := h
    exact ⟨hst.symm,y,x,hy,hx,adj_symm he⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem projected_external_edge {g : Graph n} {u a b : (Fin n)} (P : CleanMid g q u a b)
    {x y : Away u} (he : g.adj x.val y.val=true) :
    (fusedGraph g P.au P.ab).Adj (project P.au P.ab x) (project P.au P.ab y) := by
  refine ⟨?_,x,y,rfl,rfl,he⟩
  intro h
  by_cases hx : project P.au P.ab x=fuseRep P.au P.ab
  · have hy := h.symm.trans hx
    rcases (project_eq_rep_iff P.au P.ab x).mp hx with e|e <;>
      rcases (project_eq_rep_iff P.au P.ab y).mp hy with f|f
    · exact adj_ne he (e.trans f.symm)
    · exact P.noAB (by simpa [e,f] using he)
    · exact P.noAB (by simpa [e,f] using adj_symm he)
    · exact adj_ne he (e.trans f.symm)
  · exact adj_ne he (congrArg Subtype.val (project_inj_off_rep P.au P.ab h hx))

/-- With no common exterior neighbor, the old edge map is injective
on ordered external edges. This is the nontrivial reason reduced
edge deletion corresponds to actual original edge deletion. -/
theorem projected_edge_inj {g : Graph n} {u a b : (Fin n)} (P : CleanMid g q u a b)
    {x y s t : Away u} (he : g.adj x.val y.val=true) (hf : g.adj s.val t.val=true)
    (hx : project P.au P.ab x=project P.au P.ab s)
    (hy : project P.au P.ab y=project P.au P.ab t) : x=s ∧ y=t := by
  have hne := (projected_external_edge P he).1
  by_cases hxr : project P.au P.ab x=fuseRep P.au P.ab
  · have hyr : project P.au P.ab y≠fuseRep P.au P.ab :=
      fun h=>hne (hxr.trans h.symm)
    have hyt := project_inj_off_rep P.au P.ab hy hyr
    subst t
    refine ⟨?_,rfl⟩
    rcases (project_eq_rep_iff P.au P.ab x).mp hxr with ex|ex <;>
      rcases (project_eq_rep_iff P.au P.ab s).mp (hx.symm.trans hxr) with es|es
    · exact Subtype.ext (ex.trans es.symm)
    · exact False.elim (P.noCommon y.val y.property (by simpa [ex] using he) (by simpa [es] using hf))
    · exact False.elim (P.noCommon y.val y.property (by simpa [es] using hf) (by simpa [ex] using he))
    · exact Subtype.ext (ex.trans es.symm)
  · have hxs := project_inj_off_rep P.au P.ab hx hxr
    subst s
    refine ⟨rfl,?_⟩
    by_cases hyr : project P.au P.ab y=fuseRep P.au P.ab
    · rcases (project_eq_rep_iff P.au P.ab y).mp hyr with ey|ey <;>
        rcases (project_eq_rep_iff P.au P.ab t).mp (hy.symm.trans hyr) with et|et
      · exact Subtype.ext (ey.trans et.symm)
      · exact False.elim (P.noCommon x.val x.property (by simpa [ey] using adj_symm he) (by simpa [et] using adj_symm hf))
      · exact False.elim (P.noCommon x.val x.property (by simpa [et] using adj_symm hf) (by simpa [ey] using adj_symm he))
      · exact Subtype.ext (ey.trans et.symm)
    · exact project_inj_off_rep P.au P.ab hy hyr

set_option maxHeartbeats 800000 in
theorem fused_remove_external {g : Graph n} {u a b : (Fin n)} (P : CleanMid g q u a b)
    (x y : Away u) (he : g.adj x.val y.val=true) :
    nativeRemove (fusedGraph g P.au P.ab) (project P.au P.ab x) (project P.au P.ab y) =
      fusedGraph (removeEdge g x.val y.val) P.au P.ab := by
  ext s t
  constructor
  · rintro ⟨⟨hst,v,w,hv,hw,hg⟩,hno⟩
    refine ⟨hst,v,w,hv,hw,?_⟩
    have hn : ¬((v.val=x.val∧w.val=y.val)∨(v.val=y.val∧w.val=x.val)) := by
      rintro (⟨h1,h2⟩|⟨h1,h2⟩)
      · exact hno (Or.inl ⟨(hv.symm.trans (congrArg (project P.au P.ab) (Subtype.ext h1))),
            (hw.symm.trans (congrArg (project P.au P.ab) (Subtype.ext h2)))⟩)
      · exact hno (Or.inr ⟨(hv.symm.trans (congrArg (project P.au P.ab) (Subtype.ext h1))),
            (hw.symm.trans (congrArg (project P.au P.ab) (Subtype.ext h2)))⟩)
    simp [removeEdge,hg]
    tauto
  · rintro ⟨hst,v,w,hv,hw,hr⟩
    have hg : g.adj v.val w.val=true := by
      change (g.adj v.val w.val && _) = true at hr
      simp only [Bool.and_eq_true] at hr
      exact hr.1
    refine ⟨⟨hst,v,w,hv,hw,hg⟩,?_⟩
    rintro (⟨hs,ht⟩|⟨hs,ht⟩)
    · have ep := projected_edge_inj P hg he (hv.trans hs) (hw.trans ht)
      obtain ⟨rfl,rfl⟩ := ep
      simp [removeEdge] at hr
    · have ep := projected_edge_inj P hg (adj_symm he) (hv.trans hs) (hw.trans ht)
      obtain ⟨rfl,rfl⟩ := ep
      simp [removeEdge] at hr

/-- An external edge removal preserves the mid vertex neighborhood. -/
theorem CleanMid.removeExternal {g : Graph n} {u a b : (Fin n)} (P : CleanMid g q u a b)
    (x y : Away u) : CleanMid (removeEdge g x.val y.val) q u a b := by
  refine ⟨P.hu,⟨P.ab,?_⟩,?_,?_⟩
  · intro w
    simpa [removeEdge,x.property.symm,y.property.symm] using P.mid.2 w
  · intro he
    change (g.adj a b && _) = true at he
    simp only [Bool.and_eq_true] at he
    exact P.noAB he.1
  · intro x hx ha hb
    change (g.adj a x && _) = true at ha
    change (g.adj b x && _) = true at hb
    simp only [Bool.and_eq_true] at ha hb
    exact P.noCommon x hx ha.1 hb.1

def projectedRoot {g : Graph n} {u a b : (Fin n)} (P : CleanMid g q u a b) (i : (Fin 4)) : CutV u b :=
  project P.au P.ab ⟨q i,(P.hu i).symm⟩

#print axioms cleanMid
#print axioms projected_external_edge
#print axioms projected_edge_inj
#print axioms fused_remove_external
#print axioms CleanMid.removeExternal
end
end LovaszMin.FourGenericContractionGeometry
