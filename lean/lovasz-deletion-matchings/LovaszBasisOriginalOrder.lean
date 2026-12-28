/-
UNCOMPILED candidate: faithful full generation order for the original
Lovasz basis problem, He arXiv:2612.41226v1, §1, Lemma 4.1.
Each of the three forward operations is represented by its actual
reconstructed predecessor and a root-fixing native graph isomorphism.
The forward matching proofs explicitly lift all three deletion
matchings. No assumed preservation, no graph census, no solver.
-/
import LovaszBasisCatalogFinal
import Mathlib.Logic.Relation

namespace LovaszMin.BasisCatalog

open Classical
noncomputable section

section ForwardPairing

variable {n:ℕ} {g:Graph n} {u v q:Fin n}

/-- Native mate on the surviving vertices, extended by identity only
on the two removed vertices. This extension never matches a removed
vertex to a retained vertex. -/
def cutMate {K:SimpleGraph (CutV u v)} {r:CutV u v}
    {R:CutV u v→CutV u v→Prop} (h:NativePairing K {r} R)
    (x:Fin n) : Fin n :=
  if hx:x≠u ∧ x≠v then (pairMate h ⟨x,hx⟩).val else x

theorem cutMate_value {K:SimpleGraph (CutV u v)} {r:CutV u v}
    {R:CutV u v→CutV u v→Prop} (h:NativePairing K {r} R)
    (x:CutV u v) : cutMate h x.val=(pairMate h x).val := by
  simp [cutMate,x.property]

theorem cutMate_kept {K:SimpleGraph (CutV u v)} {r:CutV u v}
    {R:CutV u v→CutV u v→Prop} (h:NativePairing K {r} R)
    {x:Fin n} (hx:x≠u ∧ x≠v) :
    cutMate h x≠u ∧ cutMate h x≠v := by
  simpa [cutMate,hx] using (pairMate h ⟨x,hx⟩).property

theorem cutMate_laws {K:SimpleGraph (CutV u v)} {r:CutV u v}
    {R:CutV u v→CutV u v→Prop} (h:NativePairing K {r} R)
    (x:CutV u v) (hx:x≠r) :
    cutMate h x.val≠r.val ∧
      cutMate h (cutMate h x.val)=x.val ∧ R x (pairMate h x) := by
  have hr := pairMate_relation h hx
  have hret := (h.2.1 _ _ hr).2.1
  have hn : pairMate h x≠r := by simpa using hret
  have hi := pairMate_unique h (h.1 _ _ hr)
  rw [cutMate_value,cutMate_value,hi]
  exact ⟨fun he=>hn (Subtype.ext he),rfl,hr⟩

/-- Add a matched pair of new vertices to ANY surviving pairing
whose selected edges remain original edges. This covers operation
(3) and operation (2) when the subdivided edge is not selected.
The new vertices explicitly match one another. -/
theorem forward_add_pair {K:SimpleGraph (CutV u v)} {r:CutV u v}
    {R:CutV u v→CutV u v→Prop} (h:NativePairing K {r} R)
    (euv:g.adj u v=true)
    (keep : ∀ x y:CutV u v,R x y → g.adj x.val y.val=true) :
    NativePerfect (decode g) {r.val} := by
  have huv := adj_ne euv
  let m : Fin n→Fin n := fun x =>
    if x=u then v else if x=v then u else cutMate h x
  have laws (x:Fin n) (hx:x≠r.val) :
      m x≠r.val ∧ m (m x)=x ∧ (decode g).Adj x (m x) := by
    by_cases hu:x=u
    · subst x
      exact ⟨by simp [m,r.property.2.symm],by simp [m,huv.symm],
        by simpa [m,decode] using euv⟩
    by_cases hv:x=v
    · subst x
      exact ⟨by simp [m,huv.symm,r.property.1.symm],by simp [m,huv.symm],
        by simpa [m,huv.symm,decode] using adj_symm euv⟩
    have hcut : (⟨x,hu,hv⟩:CutV u v)≠r := fun he=>hx (congrArg Subtype.val he)
    have hkept := cutMate_kept h ⟨hu,hv⟩
    obtain ⟨hn,hi,hr⟩ := cutMate_laws h ⟨x,hu,hv⟩ hcut
    exact ⟨by simpa [m,hu,hv] using hn,
      by simpa [m,hu,hv,hkept.1,hkept.2] using hi,
      by simpa [m,hu,hv,cutMate,decode] using keep _ _ hr⟩
  exact native_perfect_of_mate _ _ m (fun x hx=>(laws x hx).1)
    (fun x hx=>(laws x hx).2.1) (fun x hx=>(laws x hx).2.2)

theorem forward_K2_admissible {r:I→Fin n}
    (hu:NonRoot r u) (hv:NonRoot r v) (hlu:Leaf g u v) (hlv:Leaf g v u)
    (h:NativeAdmissible (cutGraph g u v) (fun i=>{cutRoot hu hv i})) :
    NativeAdmissible (decode g) (fun i=>{r i}) := by
  intro i
  obtain ⟨R,hR⟩ := h i
  exact forward_add_pair hR ((hlu v).mpr rfl)
    (fun x y hr=>(hR.2.1 x y hr).2.2)

section Subdivision
variable {r:I→Fin n} {a b:Fin n} (P:SubdivisionCut g r u v a b)

local notation "a0" => (Subtype.mk a (And.intro P.au P.av) : CutV u v)
local notation "b0" => (Subtype.mk b (And.intro P.bu P.bv) : CutV u v)
local notation "K" => suppressedGraph g u v a b P.ab

/-- Forward case in which the old shortcut is not used. All selected
old edges are genuine edges in the subdivided graph; the two new
middle vertices are matched. A selected reverse shortcut would also
select the forward shortcut by symmetry, so both are excluded. -/
theorem forward_subdivision_unused (i:I) {R:CutV u v→CutV u v→Prop}
    (h:NativePairing K {cutRoot P.hu P.hv i} R) (hno:¬R a0 b0) :
    NativePerfect (decode g) {r i} := by
  apply forward_add_pair h ((P.uMid.2 v).mpr (Or.inr rfl))
  intro x y hr
  rcases (h.2.1 _ _ hr).2.2 with he|⟨hxa,hyb⟩|⟨hxb,hya⟩
  · exact he
  · have hx : x=a0 := Subtype.ext hxa
    have hy : y=b0 := Subtype.ext hyb
    rw [hx,hy] at hr
    exact False.elim (hno hr)
  · have hx : x=b0 := Subtype.ext hxb
    have hy : y=a0 := Subtype.ext hya
    rw [hx,hy] at hr
    exact False.elim (hno (h.1 _ _ hr))

/-- Forward case in which the old shortcut IS used. Remove exactly
the a-b pair and replace it by a-u and v-b. All other old selected
pairs are preserved. The four vertices are distinct by the clean
subdivision hypotheses; old selected a and b cannot be deleted. -/
theorem forward_subdivision_used (i:I) {R:CutV u v→CutV u v→Prop}
    (h:NativePairing K {cutRoot P.hu P.hv i} R) (hab:R a0 b0) :
    NativePerfect (decode g) {r i} := by
  let r0 := cutRoot P.hu P.hv i
  have haR : a0≠r0 := by simpa using (h.2.1 _ _ hab).1
  have hbR : b0≠r0 := by simpa using (h.2.1 _ _ hab).2.1
  have har : a≠r i := fun he=>haR (Subtype.ext he)
  have hbr : b≠r i := fun he=>hbR (Subtype.ext he)
  have haMate : cutMate h a=b := by
    have hh := cutMate_value h a0
    change cutMate h a=(pairMate h a0).val at hh
    exact hh.trans (congrArg Subtype.val (pairMate_unique h hab))
  have hbMate : cutMate h b=a := by
    have hh := cutMate_value h b0
    change cutMate h b=(pairMate h b0).val at hh
    exact hh.trans (congrArg Subtype.val (pairMate_unique h (h.1 _ _ hab)))
  have eau : g.adj a u=true := adj_symm ((P.uMid.2 a).mpr (Or.inl rfl))
  have evb : g.adj v b=true := (P.vMid.2 b).mpr (Or.inr rfl)
  let m : Fin n→Fin n := fun x =>
    if x=u then a else if x=a then u else if x=v then b
    else if x=b then v else cutMate h x
  have preserved (x:Fin n) (hxr:x≠r i) (hxu:x≠u) (hxv:x≠v) (hxa:x≠a) (hxb:x≠b) :
      cutMate h x≠r i ∧ cutMate h (cutMate h x)=x ∧
      cutMate h x≠u ∧ cutMate h x≠v ∧ cutMate h x≠a ∧ cutMate h x≠b ∧
      g.adj x (cutMate h x)=true := by
    let x0 : CutV u v := ⟨x,hxu,hxv⟩
    have hx0 : x0≠r0 := fun he=>hxr (congrArg Subtype.val he)
    obtain ⟨hn,hi,hR⟩ := cutMate_laws h x0 hx0
    have hkeep := cutMate_kept h ⟨hxu,hxv⟩
    have hna : cutMate h x≠a := by
      intro he
      change cutMate h (cutMate h x)=x at hi
      rw [he,haMate] at hi
      exact hxb hi.symm
    have hnb : cutMate h x≠b := by
      intro he
      change cutMate h (cutMate h x)=x at hi
      rw [he,hbMate] at hi
      exact hxa hi.symm
    have he : g.adj x (cutMate h x)=true := by
      rcases (h.2.1 _ _ hR).2.2 with he|⟨he,_⟩|⟨he,_⟩
      · simpa [x0,cutMate,hxu,hxv] using he
      · exact False.elim (hxa he)
      · exact False.elim (hxb he)
    exact ⟨hn,hi,hkeep.1,hkeep.2,hna,hnb,he⟩
  have laws (x:Fin n) (hx:x≠r i) :
      m x≠r i ∧ m (m x)=x ∧ (decode g).Adj x (m x) := by
    by_cases hu:x=u
    · subst x
      exact ⟨by simpa [m] using har,by simp [m,P.au],
        by simpa [m,decode] using adj_symm eau⟩
    by_cases ha:x=a
    · subst x
      exact ⟨by simpa [m,P.au] using P.hu i,by simp [m,P.au],
        by simpa [m,P.au,decode] using eau⟩
    by_cases hv:x=v
    · subst x
      exact ⟨by simpa [m,P.uv.symm,P.av.symm] using hbr,
        by simp [m,P.uv.symm,P.av.symm,P.bu,P.ab.symm,P.bv],
        by simpa [m,P.uv.symm,P.av.symm,decode] using evb⟩
    by_cases hb:x=b
    · subst x
      exact ⟨by simpa [m,P.bu,P.ab.symm,P.bv] using P.hv i,
        by simp [m,P.bu,P.ab.symm,P.bv,P.uv.symm,P.av.symm],
        by simpa [m,P.bu,P.ab.symm,P.bv,decode] using adj_symm evb⟩
    obtain ⟨hn,hi,hnu,hnv,hna,hnb,he⟩ := preserved x hx hu hv ha hb
    exact ⟨by simpa [m,hu,hv,ha,hb] using hn,
      by simpa [m,hu,hv,ha,hb,hnu,hnv,hna,hnb] using hi,
      by simpa [m,hu,hv,ha,hb,decode] using he⟩
  exact native_perfect_of_mate _ _ m (fun x hx=>(laws x hx).1)
    (fun x hx=>(laws x hx).2.1) (fun x hx=>(laws x hx).2.2)

theorem forward_subdivision_admissible
    (h : NativeAdmissible K (fun i=>{cutRoot P.hu P.hv i})) :
    NativeAdmissible (decode g) (fun i=>{r i}) := by
  intro i
  obtain ⟨R,hR⟩ := h i
  by_cases he:R a0 b0
  · exact forward_subdivision_used P i hR he
  · exact forward_subdivision_unused P i hR he

end Subdivision
end ForwardPairing

/-- Exact finite vertex-set decomposition into the retained vertices
and the two new vertices. This is used to verify the forward geometric
meaning of the predecessor construction, not as another graph model. -/
def insertPairEquiv {n:ℕ} {u v:Fin n} (hne:u≠v) :
    (CutV u v ⊕ Bool) ≃ Fin n := by
  let f : CutV u v ⊕ Bool → Fin n := fun x =>
    match x with
    | .inl w=>w.val
    | .inr b=>if b then v else u
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · rintro (x|b) (y|c) h
    · exact congrArg Sum.inl (Subtype.ext h)
    · cases c
      · exact False.elim (x.property.1 h)
      · exact False.elim (x.property.2 h)
    · cases b
      · exact False.elim (y.property.1 h.symm)
      · exact False.elim (y.property.2 h.symm)
    · cases b <;> cases c <;> simp_all [f,hne,hne.symm]
  · intro x
    by_cases hu:x=u
    · exact ⟨.inr false,by simp [f,hu]⟩
    by_cases hv:x=v
    · exact ⟨.inr true,by simp [f,hv]⟩
    exact ⟨.inl ⟨x,hu,hv⟩,rfl⟩

def addK2Graph {V:Type*} (H:SimpleGraph V) : SimpleGraph (V⊕Bool) where
  Adj x y := match x,y with
    | .inl x,.inl y=>H.Adj x y
    | .inr b,.inr c=>b≠c
    | _,_=>False
  symm := by
    constructor
    rintro (x|b) (y|c) h <;> first | exact h.symm | exact h.symm | exact h
  loopless := by
    constructor
    rintro (x|b) h
    · exact H.ne_of_adj h rfl
    · exact h rfl

/-- Operation (2) literally replaces the old edge a-b with
a-false-true-b, no other change. -/
def bisubdivisionGraph {V:Type*} (H:SimpleGraph V) (a b:V) :
    SimpleGraph (V⊕Bool) where
  Adj x y := match x,y with
    | .inl x,.inl y=>(nativeRemove H a b).Adj x y
    | .inl x,.inr c=>if c then x=b else x=a
    | .inr c,.inl x=>if c then x=b else x=a
    | .inr c,.inr d=>c≠d
  symm := by
    constructor
    rintro (x|c) (y|d) h
    · exact h.symm
    · exact h
    · exact h
    · exact h.symm
  loopless := by
    constructor
    rintro (x|c) h
    · exact (nativeRemove H a b).ne_of_adj h rfl
    · exact h rfl

theorem K2_geometric_iso {n:ℕ} {g:Graph n} {u v:Fin n}
    (hlu:Leaf g u v) (hlv:Leaf g v u) :
    Nonempty (addK2Graph (cutGraph g u v) ≃g decode g) := by
  have huv := adj_ne ((hlu v).mpr rfl)
  refine ⟨⟨insertPairEquiv huv,?_⟩⟩
  rintro (x|b) (y|c)
  · rfl
  · cases c
    · change g.adj x.val u=true ↔ False
      exact ⟨fun h=>x.property.2 ((hlu _).mp (adj_symm h)),False.elim⟩
    · change g.adj x.val v=true ↔ False
      exact ⟨fun h=>x.property.1 ((hlv _).mp (adj_symm h)),False.elim⟩
  · cases b
    · change g.adj u y.val=true ↔ False
      exact ⟨fun h=>y.property.2 ((hlu _).mp h),False.elim⟩
    · change g.adj v y.val=true ↔ False
      exact ⟨fun h=>y.property.1 ((hlv _).mp h),False.elim⟩
  · cases b <;> cases c
    · change g.adj u u=true ↔ false≠false
      simp [g.loopless]
    · change g.adj u v=true ↔ false≠true
      simp [(hlu v).mpr rfl]
    · change g.adj v u=true ↔ true≠false
      simp [(hlv u).mpr rfl]
    · change g.adj v v=true ↔ true≠true
      simp [g.loopless]

theorem subdivision_geometric_iso {n:ℕ} {g:Graph n} {r:I→Fin n}
    {u v a b:Fin n} (P:SubdivisionCut g r u v a b) :
    Nonempty (bisubdivisionGraph (suppressedGraph g u v a b P.ab)
      ⟨a,P.au,P.av⟩ ⟨b,P.bu,P.bv⟩ ≃g decode g) := by
  refine ⟨⟨insertPairEquiv P.uv,?_⟩⟩
  rintro (x|c) (y|d)
  · change g.adj x.val y.val=true ↔
      (g.adj x.val y.val=true ∨ (x.val=a ∧ y.val=b) ∨ (x.val=b ∧ y.val=a)) ∧
      ¬((x=⟨a,P.au,P.av⟩ ∧ y=⟨b,P.bu,P.bv⟩) ∨
        (x=⟨b,P.bu,P.bv⟩ ∧ y=⟨a,P.au,P.av⟩))
    constructor
    · intro he
      refine ⟨Or.inl he,?_⟩
      rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
      · exact P.absent he
      · exact P.absent (adj_symm he)
    · rintro ⟨he,hn⟩
      rcases he with he|⟨hx,hy⟩|⟨hx,hy⟩
      · exact he
      · exact False.elim (hn (Or.inl ⟨Subtype.ext hx,Subtype.ext hy⟩))
      · exact False.elim (hn (Or.inr ⟨Subtype.ext hx,Subtype.ext hy⟩))
  · cases d
    · change g.adj x.val u=true ↔ x=⟨a,P.au,P.av⟩
      rw [g.symm]
      simpa [x.property.2,Subtype.ext_iff] using P.uMid.2 x.val
    · change g.adj x.val v=true ↔ x=⟨b,P.bu,P.bv⟩
      rw [g.symm]
      simpa [x.property.1,Subtype.ext_iff] using P.vMid.2 x.val
  · cases c
    · change g.adj u y.val=true ↔ y=⟨a,P.au,P.av⟩
      simpa [y.property.2,Subtype.ext_iff] using P.uMid.2 y.val
    · change g.adj v y.val=true ↔ y=⟨b,P.bu,P.bv⟩
      simpa [y.property.1,Subtype.ext_iff] using P.vMid.2 y.val
  · cases c <;> cases d
    · change g.adj u u=true ↔ false≠false
      simp [g.loopless]
    · change g.adj u v=true ↔ false≠true
      simp [(P.uMid.2 v).mpr (Or.inr rfl)]
    · change g.adj v u=true ↔ true≠false
      simp [(P.vMid.2 u).mpr (Or.inl rfl)]
    · change g.adj v v=true ↔ true≠true
      simp [g.loopless]

/-- Root marks are distinct and are carried pointwise by the
isomorphisms of every original generation operation. -/
structure RootedGraph where
  n : ℕ
  g : Graph n
  r : I→Fin n
  injective : Function.Injective r

def RootedGraph.Admissible (A:RootedGraph) : Prop :=
  ∀ i,Perfect A.g (some (A.r i))

def RootedGraph.NativeAdmissible (A:RootedGraph) : Prop :=
  LovaszMin.NativeAdmissible (decode A.g) (fun i=>{A.r i})

theorem RootedGraph.admissible_iff_native (A:RootedGraph) :
    A.Admissible ↔ A.NativeAdmissible := by
  constructor <;> intro h i
  · apply (pairing_transport (Equiv.refl (Fin A.n)) (decode A.g) {A.r i}
      (some (A.r i)) (by intro v; simp [eq_comm])).mpr
    simpa [encode_decode] using h i
  · have hp := (pairing_transport (Equiv.refl (Fin A.n)) (decode A.g) {A.r i}
      (some (A.r i)) (by intro v; simp [eq_comm])).mp (h i)
    simpa [encode_decode] using hp

/-- The exact three forward operations, with the predecessor's
vertex names permitted to be relabeled by an isomorphism fixing the
distinguished roots. The target graph explicitly records the valid
new edge, free K2, or two-subdivided path. K2 and subdivision geometry
has been checked by the above sum-type isomorphisms. -/
inductive GenStep (A B:RootedGraph) : Prop where
  | edge (a b:Fin B.n) (h:B.g.adj a b=true)
      (e:decode A.g≃g nativeRemove (decode B.g) a b)
      (hr:∀ i,e (A.r i)=B.r i) : GenStep A B
  | addK2 (u v:Fin B.n) (hu:NonRoot B.r u) (hv:NonRoot B.r v)
      (hlu:Leaf B.g u v) (hlv:Leaf B.g v u)
      (e:decode A.g≃g cutGraph B.g u v)
      (hr:∀ i,e (A.r i)=cutRoot hu hv i) : GenStep A B
  | subdivision (u v a b:Fin B.n) (P:SubdivisionCut B.g B.r u v a b)
      (e:decode A.g≃g suppressedGraph B.g u v a b P.ab)
      (hr:∀ i,e (A.r i)=cutRoot P.hu P.hv i) : GenStep A B

theorem GenStep.preserves {A B:RootedGraph} (h:GenStep A B) :
    A.Admissible→B.Admissible := by
  intro ha
  have hA := (A.admissible_iff_native).mp ha
  apply (B.admissible_iff_native).mpr
  cases h with
  | edge a b he e hr =>
    intro i
    obtain ⟨R,hR⟩ := (native_perfect_iso e (hr i)).mp (hA i)
    exact ⟨R,native_pairing_of_edge_removal hR⟩
  | addK2 u v hu hv hlu hlv e hr =>
    exact forward_K2_admissible hu hv hlu hlv
      (fun i=>(native_perfect_iso e (hr i)).mp (hA i))
  | subdivision u v a b P e hr =>
    exact forward_subdivision_admissible P
      (fun i=>(native_perfect_iso e (hr i)).mp (hA i))

/-- Directed adjacent pairs count exactly twice the number of native
undirected edges, avoiding any dependence on a chosen orientation
or on an external edge-count oracle. Strict growth in this count
and vertex count yields the same lexicographic order. -/
abbrev OrderedEdges {V:Type*} (G:SimpleGraph V) :=
  {p:V×V // G.Adj p.1 p.2}

def orderedEdgesEquiv {V W:Type*} {G:SimpleGraph V} {H:SimpleGraph W}
    (e:G≃g H) : OrderedEdges G ≃ OrderedEdges H where
  toFun x := ⟨(e x.val.1,e x.val.2),e.map_adj_iff.mpr x.property⟩
  invFun y := ⟨(e.symm y.val.1,e.symm y.val.2),e.symm.map_adj_iff.mpr y.property⟩
  left_inv x := Subtype.ext (by simp)
  right_inv x := Subtype.ext (by simp)

def RootedGraph.edgeMeasure (A:RootedGraph) : ℕ := Fintype.card (OrderedEdges (decode A.g))

def Grows (A B:RootedGraph) : Prop :=
  A.n < B.n ∨ (A.n=B.n ∧ A.edgeMeasure < B.edgeMeasure)

theorem Grows.trans {A B C:RootedGraph} (hAB:Grows A B) (hBC:Grows B C) :
    Grows A C := by unfold Grows at *; omega

theorem Grows.irrefl (A:RootedGraph) : ¬Grows A A := by unfold Grows; omega

theorem cut_card_lt {n:ℕ} (u v:Fin n) :
    Fintype.card (CutV u v) < n := by
  have h := Fintype.card_lt_of_injective_of_notMem
    (f:=fun x:CutV u v=>x.val) Subtype.val_injective (b:=u)
    (by rintro ⟨x,h⟩; exact x.property.1 h)
  simpa using h

theorem remove_edgeCount_lt {V:Type*} [Fintype V] (G:SimpleGraph V)
    (a b:V) (he:G.Adj a b) :
    Fintype.card (OrderedEdges (nativeRemove G a b)) < Fintype.card (OrderedEdges G) := by
  let f : OrderedEdges (nativeRemove G a b)→OrderedEdges G :=
    fun x=>⟨x.val,x.property.1⟩
  have hinj : Function.Injective f := fun x y h=>Subtype.ext (congrArg (fun z:OrderedEdges G=>z.val) h)
  have hn : (⟨(a,b),he⟩:OrderedEdges G)∉Set.range f := by
    rintro ⟨x,h⟩
    have hp : x.val=(a,b) := congrArg Subtype.val h
    exact x.property.2 (Or.inl ⟨congrArg Prod.fst hp,congrArg Prod.snd hp⟩)
  exact Fintype.card_lt_of_injective_of_notMem f hinj hn

theorem GenStep.grows {A B:RootedGraph} (h:GenStep A B) : Grows A B := by
  cases h with
  | edge a b he e hr =>
    have hn : A.n=B.n := by simpa using Fintype.card_congr e.toEquiv
    have hed := Fintype.card_congr (orderedEdgesEquiv e)
    have hlt := remove_edgeCount_lt (decode B.g) a b he
    exact Or.inr ⟨hn,by simpa [RootedGraph.edgeMeasure,hed] using hlt⟩
  | addK2 u v hu hv hlu hlv e hr =>
    have hn : A.n=Fintype.card (CutV u v) := by simpa using Fintype.card_congr e.toEquiv
    exact Or.inl (by rw [hn]; exact cut_card_lt u v)
  | subdivision u v a b P e hr =>
    have hn : A.n=Fintype.card (CutV u v) := by simpa using Fintype.card_congr e.toEquiv
    exact Or.inl (by rw [hn]; exact cut_card_lt u v)

/-- Exact original generation relation, requiring at least one
operation. Isomorphisms are already permitted within each step, but
are not themselves counted as strictly increasing operations. -/
abbrev Generated (A B:RootedGraph) : Prop := Relation.TransGen GenStep A B

theorem generated_preserves {A B:RootedGraph} (h:Generated A B) :
    A.Admissible→B.Admissible := by
  intro ha
  induction h with
  | single h=>exact h.preserves ha
  | tail _ h ih=>exact h.preserves ih

theorem generated_grows {A B:RootedGraph} (h:Generated A B) : Grows A B := by
  induction h with
  | single h=>exact h.grows
  | tail _ h ih=>exact ih.trans h.grows

theorem generated_not_iso {A B:RootedGraph} (h:Generated A B) :
    IsEmpty (decode A.g≃g decode B.g) := by
  refine ⟨fun e=>?_⟩
  have hn : A.n=B.n := by simpa using Fintype.card_congr e.toEquiv
  have he : A.edgeMeasure=B.edgeMeasure := Fintype.card_congr (orderedEdgesEquiv e)
  have hg := generated_grows h
  unfold Grows at hg
  omega

theorem admissible_chain_iff_last (B:RootedGraph) :
    (∃ A, A.Admissible ∧ Generated A B) ↔
      ∃ A, A.Admissible ∧ GenStep A B := by
  constructor
  · rintro ⟨A,hA,h⟩
    cases h with
    | single hs=>exact ⟨A,hA,hs⟩
    | tail hprefix last=>exact ⟨_,generated_preserves hprefix hA,last⟩
  · rintro ⟨A,hA,h⟩
    exact ⟨A,hA,Relation.TransGen.single h⟩

/-- The original paper's minimality for the generation order:
admissible and no nonempty sequence of legitimate generation steps
from another admissible rooted graph. The preceding strict-growth
theorem shows that this excludes only non-isomorphic predecessors,
as required by the original basis definition. -/
def OriginalBasis (B:RootedGraph) : Prop :=
  B.Admissible ∧ ¬∃ A,A.Admissible ∧ Generated A B

/-- Convert a genuine finite native predecessor to a finite-label
RootedGraph using the existing encode interface. -/
def rootedOfNative {V:Type*} [Fintype V] (G:SimpleGraph V) (r:I→V)
    (hr:Function.Injective r) : RootedGraph where
  n := Fintype.card V
  g := encode (Fintype.equivFin V) G
  r := (Fintype.equivFin V) ∘ r
  injective := (Fintype.equivFin V).injective.comp hr

def rootedOfNative_iso {V:Type*} [Fintype V] (G:SimpleGraph V) (r:I→V)
    (hr:Function.Injective r) :
    decode (rootedOfNative G r hr).g≃g G where
  toEquiv := (Fintype.equivFin V).symm
  map_rel_iff' := by intro a b; simp [rootedOfNative,encode,decode] <;> rfl

theorem rootedOfNative_root {V:Type*} [Fintype V] (G:SimpleGraph V) (r:I→V)
    (hr:Function.Injective r) (i:I) :
    rootedOfNative_iso G r hr ((rootedOfNative G r hr).r i)=r i := by
  exact (Fintype.equivFin V).symm_apply_apply (r i)

theorem rootedOfNative_admissible {V:Type*} [Fintype V] (G:SimpleGraph V) (r:I→V)
    (hr:Function.Injective r) (h:NativeAdmissible G (fun i=>{r i})) :
    (rootedOfNative G r hr).Admissible := by
  intro i
  exact (pairing_transport (Fintype.equivFin V) G {r i}
      (some (Fintype.equivFin V (r i))) (by intro v; simp [eq_comm])).mp (h i)

/-- This is the missing bridge to the unabridged original basis
predicate: every local predecessor that exists is an actual generator
in the original relation, and every nonempty generator chain has an
admissible last predecessor. -/
theorem original_basis_iff_local (B:RootedGraph) :
    OriginalBasis B ↔ NoAdmissibleLastStep B.g B.r := by
  unfold OriginalBasis
  rw [admissible_chain_iff_last]
  constructor
  · rintro ⟨hB,hno⟩
    refine ⟨hB,B.injective,?_ ,?_,?_⟩
    · intro a b hab
      by_contra h
      have hdel : ∀ i,Perfect (removeEdge B.g a b) (some (B.r i)) := by
        intro i
        by_contra hi
        exact h ⟨i,hi⟩
      let G := nativeRemove (decode B.g) a b
      have hn : NativeAdmissible G (fun i=>{B.r i}) := by
        intro i
        apply (pairing_transport (Equiv.refl (Fin B.n)) G {B.r i} (some (B.r i))
          (by intro v; simp [eq_comm])).mpr
        simpa [G,encode_remove,encode_decode] using hdel i
      let A := rootedOfNative G B.r B.injective
      exact hno ⟨A,rootedOfNative_admissible G B.r B.injective hn,
        GenStep.edge a b hab (rootedOfNative_iso G B.r B.injective)
         (rootedOfNative_root G B.r B.injective)⟩
    · intro u v hu hv hlu hlv h
      let r0 := cutRoot hu hv
      have hir : Function.Injective r0 := fun i j he=>B.injective (congrArg Subtype.val he)
      let G := cutGraph B.g u v
      let A := rootedOfNative G r0 hir
      exact hno ⟨A,rootedOfNative_admissible G r0 hir h,
        GenStep.addK2 u v hu hv hlu hlv (rootedOfNative_iso G r0 hir)
          (rootedOfNative_root G r0 hir)⟩
    · intro u v a b P h
      let r0 := cutRoot P.hu P.hv
      have hir : Function.Injective r0 := fun i j he=>B.injective (congrArg Subtype.val he)
      let G := suppressedGraph B.g u v a b P.ab
      let A := rootedOfNative G r0 hir
      exact hno ⟨A,rootedOfNative_admissible G r0 hir h,
        GenStep.subdivision u v a b P (rootedOfNative_iso G r0 hir)
          (rootedOfNative_root G r0 hir)⟩
  · intro h
    refine ⟨h.admissible,?_⟩
    rintro ⟨A,hA,hs⟩
    have hn := (A.admissible_iff_native).mp hA
    cases hs with
    | edge a b hab e hr =>
      obtain ⟨i,hi⟩ := h.noEdgePredecessor a b hab
      have hp := (native_perfect_iso e (hr i)).mp (hn i)
      apply hi
      simpa [encode_remove,encode_decode,marks] using
        (pairing_transport (Equiv.refl (Fin B.n)) (nativeRemove (decode B.g) a b)
          {B.r i} (some (B.r i)) (by intro v; simp [eq_comm])).mp hp
    | addK2 u v hu hv hlu hlv e hr =>
      exact h.noK2Predecessor u v hu hv hlu hlv
        (fun i=>(native_perfect_iso e (hr i)).mp (hn i))
    | subdivision u v a b P e hr =>
      exact h.noSubdivisionPredecessor u v a b P
        (fun i=>(native_perfect_iso e (hr i)).mp (hn i))

/-- FINAL exact original-basis statement, with the complete nonempty
generation order, all three singleton deletions, and pointwise fixed
root labels. Together with actual canonical basis existence and the
native graph iso quotient theorem, this identifies 12 fixed-root
classes and six classes when root labels may be permuted. -/
theorem original_basis_catalog_exact (B:RootedGraph) (h:OriginalBasis B) :
    ∃! s:Signature, Represents (decode B.g) B.r s :=
  basis_catalog_exact ((original_basis_iff_local B).mp h)

theorem canonical_triangle_original_basis (A:Finset I)
    (e:ExpandedV I A≃Fin (signatureOrder (.inl A))) :
    OriginalBasis {
      n:=signatureOrder (.inl A)
      g:=encode e (TriangleGraph A)
      r:=e ∘ TriangleRoot A
      injective:=e.injective.comp (triangle_native_reduced A).roots_inj } := by
  apply (original_basis_iff_local _).mpr
  exact all_triangle_signatures_are_basis A e

theorem canonical_singleton_original_basis (c:Option I)
    (e:ExpandedV Unit (starArms c)≃Fin (signatureOrder (.inr c))) :
    OriginalBasis {
      n:=signatureOrder (.inr c)
      g:=encode e (SingletonGraph c)
      r:=e ∘ SingletonRoot c
      injective:=e.injective.comp (singleton_native_reduced c).roots_inj } := by
  apply (original_basis_iff_local _).mpr
  exact all_singleton_signatures_are_basis c e

/-- Pull all native reduced conditions through an arbitrary actual
rooted graph isomorphism. This allows the original basis theorem
to be used in BOTH directions for an arbitrary finite graph rather
than only for the finite-label canonical representatives. -/
theorem native_reduced_pull_iso {V W:Type*} {G:SimpleGraph V} {H:SimpleGraph W}
    {r:I→V} {s:I→W} (e:G≃g H) (he:∀ i,e (r i)=s i)
    (D:NativeReduced H s) : NativeReduced G r := by
  have out (x:V) (hx:OutsideRoots r x) : OutsideRoots s (e x) := by
    intro i hi
    exact hx i (e.injective (hi.trans (he i).symm))
  have two (x:V) (h:ExactlyTwo G x) : ExactlyTwo H (e x) := by
    obtain ⟨a,b,hab,h⟩ := h
    refine ⟨e a,e b,fun he=>hab (e.injective he),?_⟩
    intro y
    obtain ⟨z,rfl⟩ := e.surjective y
    simpa [e.map_adj_iff,e.injective.eq_iff] using h z
  refine ⟨?_,?_,native_minimal_pull_iso e he D.minimal,?_,?_⟩
  · intro i j h
    exact D.roots_inj (by rw [←he i,←he j,h])
  · intro i
    exact (native_perfect_iso e (he i)).mpr (D.admissible i)
  · intro x hx hleaf
    exact D.noLeaf (e x) (out x hx) ((leaf_iff_iso e x).mp hleaf)
  · intro x y hx hy htx hty hadj
    exact D.noAdjacentTwo (e x) (e y) (out x hx) (out y hy)
      (two x htx) (two y hty) (e.map_adj_iff.mpr hadj)

theorem signature_native_reduced (s:Signature) :
    NativeReduced (SignatureGraph s) (SignatureRoot s) := by
  rcases s with A|c
  · exact triangle_native_reduced A
  · exact singleton_native_reduced c

theorem original_basis_of_representation (B:RootedGraph) {s:Signature}
    (h:Represents (decode B.g) B.r s) : OriginalBasis B := by
  obtain ⟨e,he⟩ := h
  have hd := native_reduced_pull_iso e he (signature_native_reduced s)
  apply (original_basis_iff_local B).mpr
  simpa [encode_decode] using
    native_reduced_basis (decode B.g) B.r (Equiv.refl (Fin B.n)) hd

/-- Exact characterization of arbitrary rooted graphs, not simply
existence of some canonical witness. -/
theorem original_basis_iff_unique_signature (B:RootedGraph) :
    OriginalBasis B ↔ ∃! s:Signature,Represents (decode B.g) B.r s :=
  ⟨original_basis_catalog_exact B,by
    rintro ⟨s,hs,_⟩
    exact original_basis_of_representation B hs⟩

/-- Finite labels exist for every signature by the already established
exact native vertex cardinalities. No additional graph search. -/
theorem every_signature_realized (s:Signature) :
    ∃ B:RootedGraph, OriginalBasis B ∧ Represents (decode B.g) B.r s := by
  rcases s with A|c
  · let H:=TriangleGraph A
    let roots:=TriangleRoot A
    let D:=triangle_native_reduced A
    let B:=rootedOfNative H roots D.roots_inj
    have h : Represents (decode B.g) B.r (.inl A) :=
      ⟨rootedOfNative_iso H roots D.roots_inj,rootedOfNative_root H roots D.roots_inj⟩
    exact ⟨B,original_basis_of_representation B h,h⟩
  · let H:=SingletonGraph c
    let roots:=SingletonRoot c
    let D:=singleton_native_reduced c
    let B:=rootedOfNative H roots D.roots_inj
    have h : Represents (decode B.g) B.r (.inr c) :=
      ⟨rootedOfNative_iso H roots D.roots_inj,rootedOfNative_root H roots D.roots_inj⟩
    exact ⟨B,original_basis_of_representation B h,h⟩

/-- Final all-graphs qualification and exact counts. The final
signature-count computation is only over eight subsets and four
optional marked centers, with graph-theoretic completeness and
nonduplication proved separately. -/
theorem original_basis_full_catalog :
    (∀ B:RootedGraph, OriginalBasis B ↔
      ∃! s:Signature, Represents (decode B.g) B.r s) ∧
    (∀ s:Signature,∃ B:RootedGraph, OriginalBasis B ∧ Represents (decode B.g) B.r s) ∧
    (∀ a b:Signature,PermRep a b ↔ permutationKey a=permutationKey b) ∧
    Fintype.card Signature=12 ∧
    ((Finset.univ : Finset Signature).image permutationKey).card=6 :=
  ⟨original_basis_iff_unique_signature,every_signature_realized,
    permutation_shape_iff_key,signatures_count,permutation_keys_count⟩

#print axioms native_reduced_pull_iso
#print axioms original_basis_iff_unique_signature
#print axioms every_signature_realized
#print axioms original_basis_full_catalog

#print axioms forward_add_pair
#print axioms forward_K2_admissible
#print axioms forward_subdivision_unused
#print axioms forward_subdivision_used
#print axioms forward_subdivision_admissible
#print axioms K2_geometric_iso
#print axioms subdivision_geometric_iso
#print axioms GenStep.preserves
#print axioms GenStep.grows
#print axioms generated_not_iso
#print axioms admissible_chain_iff_last
#print axioms original_basis_iff_local
#print axioms original_basis_catalog_exact
#print axioms canonical_triangle_original_basis
#print axioms canonical_singleton_original_basis

end
end LovaszMin.BasisCatalog
