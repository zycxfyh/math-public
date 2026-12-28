import LovaszFourNineUnique
import LovaszBasisOriginalOrder
import LovaszFourSevenAudit

/- UNCOMPILED incremental original-degree structure proof.
At order nine a hypothetical four-test edge-minimal graph with at least
five high vertices cannot have adjacent unmarked degree-two vertices.
Use the previously qualified original one-step subdivision functions
on a constant one-root family for each of the four tests individually;
the smaller graph is actual Mathlib SimpleGraph on retained vertices.
No smaller-graph graph census, solver or assumption of distinctness
beyond the existing fixed-root reduction. -/
namespace LovaszMin.FourNineLocalReduction
open FourNineReduction FourNineCNF FourNineUnique
open BasisCatalog
open Classical
noncomputable section

def Unmarked (v : W9) : Prop := ∀ i : Test,v≠root9 i

def rootCut {u v : W9} (hu : Unmarked u) (hv : Unmarked v) (i : Test) :
    CutV u v := ⟨root9 i,(hu i).symm,(hv i).symm⟩

theorem decode_perfect {g : Graph 9} {q : W9}
    (hp : NativePerfect (decode g) {q}) : Perfect g (some q) := by
  have h := (pairing_transport (Equiv.refl W9) (decode g) {q} (some q)
    (by intro w; simp [eq_comm])).mp hp
  simpa [encode_decode] using h

theorem mid_from_degree_two {g : Graph 9} {u v : W9}
    (hd : degree g u=2) (he : g.adj u v=true) :
    ∃ a,Mid g u a v := by
  let S := Finset.univ.filter (fun w : W9=>g.adj u w=true)
  have hc : S.card=2 := by
    change (Finset.univ.filter (fun w : W9=>g.adj u w=true)).card=2
    rw [←FourSmall.degree_eq_filter_card]
    exact hd
  have hv : v∈S := by simp [S,he]
  obtain ⟨a,b,hab,hS⟩ := Finset.card_eq_two.mp hc
  have mem (w : W9) : g.adj u w=true ↔ w=a∨w=b := by
    have h : w∈S ↔ g.adj u w=true := by simp [S]
    rw [hS] at h
    simpa using h.symm
  have hv' : v=a∨v=b := (mem v).mp he
  rcases hv' with rfl|rfl
  · exact ⟨b,hab.symm,fun w=>(mem w).trans or_comm⟩
  · exact ⟨a,hab,mem⟩

/-- Store geometric information once. Projection to the existing
SubdivisionCut for an arbitrary SINGLE retained root is immediate. -/
structure LocalCut (g : Graph 9) (u v a b : W9) : Prop where
  hu : Unmarked u
  hv : Unmarked v
  uv : u≠v
  au : a≠u
  av : a≠v
  bu : b≠u
  bv : b≠v
  ab : a≠b
  uMid : Mid g u a v
  vMid : Mid g v u b
  absent : g.adj a b≠true

theorem LocalCut.oneRoot {g : Graph 9} {u v a b : W9}
    (P : LocalCut g u v a b) (i : Test) :
    SubdivisionCut g (fun _ : I=>root9 i) u v a b :=
  ⟨fun _=>P.hu i,fun _=>P.hv i,P.uv,P.au,P.av,P.bu,P.bv,P.ab,P.uMid,P.vMid,P.absent⟩

theorem clean_adjacent {g : Graph 9} (ha : AdmissibleT g fixed9)
    (hm : MinimalT g fixed9) {u v : W9}
    (hu : Unmarked u) (hv : Unmarked v)
    (hdu : degree g u=2) (hdv : degree g v=2) (euv : g.adj u v=true) :
    ∃ a b,LocalCut g u v a b := by
  obtain ⟨a,haM⟩ := mid_from_degree_two hdu euv
  obtain ⟨b,hbM'⟩ := mid_from_degree_two hdv (adj_symm euv)
  have hbM : Mid g v u b := ⟨hbM'.1.symm,fun w=>(hbM'.2 w).trans or_comm⟩
  have eua := (haM.2 a).mpr (Or.inl rfl)
  have evb := (hbM.2 b).mpr (Or.inr rfl)
  have eau := adj_symm eua
  have ebv := adj_symm evb
  have au := adj_ne eau
  have av := haM.1
  have bu := hbM.1.symm
  have bv := adj_ne ebv
  have uv := adj_ne euv
  obtain ⟨i,hi⟩ := hm u a eua
  obtain ⟨m,hM⟩ := ha i
  have hua := forced_orientation hi hM
  have hvb : m v=b := by
    have hret : fixed9 i≠some v := fun h=>hv i (Option.some.inj h).symm
    rcases (hbM.2 _).mp (hM.2 v hret).2.2 with hvu|he
    · have he := mate_symm hM uv.symm hvu
      rw [hua] at he
      exact False.elim (av he)
    · exact he
  have ab : a≠b := by
    intro he
    have h1 := mate_symm hM au.symm hua
    have h2 := mate_symm hM bv.symm hvb
    rw [he,h2] at h1
    exact uv h1.symm
  have hab0 : g.adj a b≠true := by
    intro eab
    obtain ⟨j,hj⟩ := hm a b eab
    obtain ⟨p,hp⟩ := ha j
    have hab := forced_orientation hj hp
    have hup : p u=v := by
      have hd : fixed9 j≠some u := fun h=>hu j (Option.some.inj h).symm
      rcases (haM.2 _).mp (hp.2 u hd).2.2 with hua'|huv'
      · have h := mate_symm hp au.symm hua'
        rw [hab] at h
        exact False.elim (bu h)
      · exact huv'
    obtain ⟨p',hp',hnew⟩ := four_switch hp ab au av bu bv uv hab hup eau ebv
    exact bu ((forced_orientation hj hp').symm.trans hnew)
  exact ⟨a,b,hu,hv,uv,au,av,bu,bv,ab,haM,hbM,hab0⟩

/-- Removing an edge whose endpoints are both retained does not
alter the degree-two path or the absence of the shortcut. -/
def LocalCut.removeKept {g : Graph 9} {u v a b : W9}
    (P : LocalCut g u v a b) (x y : CutV u v) :
    LocalCut (removeEdge g x.val y.val) u v a b := by
  refine ⟨P.hu,P.hv,P.uv,P.au,P.av,P.bu,P.bv,P.ab,?_,?_,?_⟩
  · refine ⟨P.uMid.1,?_⟩
    intro w
    simpa [removeEdge,x.property.1.symm,y.property.1.symm] using P.uMid.2 w
  · refine ⟨P.vMid.1,?_⟩
    intro w
    simpa [removeEdge,x.property.2.symm,y.property.2.symm] using P.vMid.2 w
  · intro he
    change (g.adj a b && _) = true at he
    simp only [Bool.and_eq_true] at he
    exact P.absent he.1

theorem suppression_admissible {g : Graph 9} {u v a b : W9}
    (P : LocalCut g u v a b) (ha : AdmissibleT g fixed9) (i : Test) :
    NativePerfect (suppressedGraph g u v a b P.ab) {rootCut P.hu P.hv i} :=
  subdivision_predecessor_admissible (r:=fun _ : I=>root9 i) (fun _=>ha i) (P.oneRoot i) 0

set_option maxHeartbeats 800000 in
/-- Removing a genuine retained edge commutes with suppression;
it is not the newly created shortcut because that old edge was absent. -/
theorem suppression_remove_real {g : Graph 9} {u v a b : W9}
    (P : LocalCut g u v a b) (x y : CutV u v)
    (hxy : g.adj x.val y.val=true) :
    nativeRemove (suppressedGraph g u v a b P.ab) x y =
      suppressedGraph (removeEdge g x.val y.val) u v a b P.ab := by
  ext s t
  have hremove : (removeEdge g x.val y.val).adj s.val t.val=true ↔
      g.adj s.val t.val=true ∧ ¬((s=x∧t=y)∨(s=y∧t=x)) := by
    simp [removeEdge,Subtype.ext_iff] <;> tauto
  have hnot : ((s.val=a∧t.val=b)∨(s.val=b∧t.val=a)) →
      ¬((s=x∧t=y)∨(s=y∧t=x)) := by
    rintro (⟨hs,ht⟩|⟨hs,ht⟩) (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    all_goals
      apply P.absent
      first | simpa [hs,ht] using hxy | simpa [hs,ht] using adj_symm hxy
  change ((g.adj s.val t.val=true∨(s.val=a∧t.val=b)∨(s.val=b∧t.val=a)) ∧
      ¬((s=x∧t=y)∨(s=y∧t=x))) ↔
      ((removeEdge g x.val y.val).adj s.val t.val=true∨(s.val=a∧t.val=b)∨(s.val=b∧t.val=a))
  rw [hremove]
  tauto

/-- Every genuine remaining edge retains a forcing test. Lift a
hypothetical surviving deleted-edge pairing in the suppressed graph
to the original graph with the actual edge removed, using the verified
one-root subdivision construction. -/
theorem suppressed_real_forced {g : Graph 9} {u v a b : W9}
    (P : LocalCut g u v a b) (hm : MinimalT g fixed9)
    (x y : CutV u v) (he : g.adj x.val y.val=true) :
    ∃ i : Test,¬NativePerfect (nativeRemove (suppressedGraph g u v a b P.ab) x y)
      {rootCut P.hu P.hv i} := by
  obtain ⟨i,hi⟩ := hm x.val y.val he
  refine ⟨i,?_⟩
  intro hp
  let g' := removeEdge g x.val y.val
  let P' := P.removeKept x y
  have hrel : nativeRemove (suppressedGraph g u v a b P.ab) x y =
      suppressedGraph g' u v a b P'.ab := suppression_remove_real P x y he
  have hnew : NativePerfect (suppressedGraph g' u v a b P'.ab) {rootCut P'.hu P'.hv i} := by
    simpa only [hrel] using hp
  have fold : NativeAdmissible (suppressedGraph g' u v a b P'.ab)
      (fun _ : I=>{rootCut P'.hu P'.hv i}) := fun _=>hnew
  have native := forward_subdivision_admissible (P'.oneRoot i) fold 0
  exact hi (decode_perfect native)

/-- If the new shortcut can be avoided, the old outer edge a-u can
be avoided by adding the matched middle pair u-v to any retained
matching. This contradicts the original edge's forcing test. -/
theorem suppressed_shortcut_forced {g : Graph 9} {u v a b : W9}
    (P : LocalCut g u v a b) (hm : MinimalT g fixed9) (x y : CutV u v)
    (hxy : (x.val=a∧y.val=b)∨(x.val=b∧y.val=a)) :
    ∃ i : Test,¬NativePerfect (nativeRemove (suppressedGraph g u v a b P.ab) x y)
      {rootCut P.hu P.hv i} := by
  have eau : g.adj a u=true := adj_symm ((P.uMid.2 a).mpr (Or.inl rfl))
  obtain ⟨i,hi⟩ := hm a u eau
  refine ⟨i,?_⟩
  rintro ⟨R,hR⟩
  let g' := removeEdge g a u
  have e' : g'.adj u v=true := by
    simpa [g',removeEdge,P.au.symm,P.av.symm,P.uv] using (P.uMid.2 v).mpr (Or.inr rfl)
  have keep (s t : CutV u v) (hst:R s t) : g'.adj s.val t.val=true := by
    have h := (hR.2.1 _ _ hst).2.2
    rcases h.1 with he|⟨hsa,htb⟩|⟨hsb,hta⟩
    · simpa [g',removeEdge,s.property.1,t.property.1] using he
    · rcases hxy with ⟨hxa,hyb⟩|⟨hxb,hya⟩
      · exact False.elim (h.2 (Or.inl ⟨Subtype.ext (hsa.trans hxa.symm),Subtype.ext (htb.trans hyb.symm)⟩))
      · exact False.elim (h.2 (Or.inr ⟨Subtype.ext (hsa.trans hya.symm),Subtype.ext (htb.trans hxb.symm)⟩))
    · rcases hxy with ⟨hxa,hyb⟩|⟨hxb,hya⟩
      · exact False.elim (h.2 (Or.inr ⟨Subtype.ext (hsb.trans hyb.symm),Subtype.ext (hta.trans hxa.symm)⟩))
      · exact False.elim (h.2 (Or.inl ⟨Subtype.ext (hsb.trans hxb.symm),Subtype.ext (hta.trans hya.symm)⟩))
  exact hi (decode_perfect (forward_add_pair hR e' keep))

theorem suppressed_minimal {g : Graph 9} {u v a b : W9}
    (P : LocalCut g u v a b) (hm : MinimalT g fixed9) :
    ∀ x y : CutV u v,(suppressedGraph g u v a b P.ab).Adj x y→
      ∃ i : Test,¬NativePerfect (nativeRemove (suppressedGraph g u v a b P.ab) x y)
        {rootCut P.hu P.hv i} := by
  intro x y he
  rcases he with h|h
  · exact suppressed_real_forced P hm x y h
  · exact suppressed_shortcut_forced P hm x y h

/-- At an endpoint replace the old neighbor on the path by the other
endpoint. Elsewhere keep all original neighbors. These maps are actual
permutations of Fin9 and their images are retained neighbors in the
suppression graph. -/
theorem preserved_neighbor {g : Graph 9} {u v a b : W9}
    (P : LocalCut g u v a b) (w : CutV u v) :
    ∃ e : Equiv.Perm W9,∀ z : W9,g.adj w.val z=true→
      ∃ z' : CutV u v,z'.val=e z ∧ (suppressedGraph g u v a b P.ab).Adj w z' := by
  by_cases hwa : w.val=a
  · refine ⟨Equiv.swap u b,?_⟩
    intro z he
    have hzb : z≠b := by intro h;exact P.absent (by simpa [hwa,h] using he)
    have hzv : z≠v := by
      intro he'
      have hh : g.adj v a=true := by simpa [hwa,he'] using adj_symm he
      rcases (P.vMid.2 a).mp hh with h|h
      · exact P.au h
      · exact P.ab h
    by_cases hzu : z=u
    · subst z
      exact ⟨⟨b,P.bu,P.bv⟩,by simp [P.bu],Or.inr (Or.inl ⟨hwa,rfl⟩)⟩
    · exact ⟨⟨z,hzu,hzv⟩,by simp [Equiv.swap_apply_of_ne_of_ne,hzu,hzb],Or.inl he⟩
  by_cases hwb : w.val=b
  · refine ⟨Equiv.swap v a,?_⟩
    intro z he
    have hza : z≠a := by intro h;exact P.absent (adj_symm (by simpa [hwb,h] using he))
    have hzu : z≠u := by
      intro he'
      have hh : g.adj u b=true := by simpa [hwb,he'] using adj_symm he
      rcases (P.uMid.2 b).mp hh with h|h
      · exact P.ab.symm h
      · exact P.bv h
    by_cases hzv : z=v
    · subst z
      exact ⟨⟨a,P.au,P.av⟩,by simp [P.av],Or.inr (Or.inr ⟨hwb,rfl⟩)⟩
    · exact ⟨⟨z,hzu,hzv⟩,by simp [Equiv.swap_apply_of_ne_of_ne,hzv,hza],Or.inl he⟩
  · refine ⟨Equiv.refl W9,?_⟩
    intro z he
    have hzu : z≠u := by
      intro he'
      have hh : g.adj u w.val=true := by simpa [he'] using adj_symm he
      rcases (P.uMid.2 w.val).mp hh with h|h
      · exact hwa h
      · exact w.property.2 h
    have hzv : z≠v := by
      intro he'
      have hh : g.adj v w.val=true := by simpa [he'] using adj_symm he
      rcases (P.vMid.2 w.val).mp hh with h|h
      · exact w.property.1 h
      · exact hwb h
    exact ⟨⟨z,hzu,hzv⟩,rfl,Or.inl he⟩

theorem preserved_degree {g : Graph 9} {u v a b : W9}
    (P : LocalCut g u v a b) (w : CutV u v) :
    degree g w.val ≤ (suppressedGraph g u v a b P.ab).degree w := by
  let K := suppressedGraph g u v a b P.ab
  obtain ⟨e,he⟩ := preserved_neighbor P w
  let emb : CutV u v ↪ W9 := ⟨Subtype.val,Subtype.val_injective⟩
  have hsub : ((decode g).neighborFinset w.val).image e ⊆ (K.neighborFinset w).map emb := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨z',hz',hadj⟩ := he x ((decode g).mem_neighborFinset w.val x |>.mp hx)
    exact Finset.mem_map.mpr ⟨z',(K.mem_neighborFinset w z' |>.mpr hadj),hz'⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ e.injective,Finset.card_map] at hcard
  change (decode g).degree w.val ≤ K.degree w at hcard
  rw [degree_decode9]
  exact hcard

/-- Degree-preserving deletion of unmarked non-high vertices. Generic
over any actual reduced graph carrying the retained subtype. -/
theorem retained_high_lower {g : Graph 9} {u v : W9} {K : SimpleGraph (CutV u v)}
    (hu : degree g u<3) (hv : degree g v<3)
    (hdeg : ∀ w : CutV u v,degree g w.val≤K.degree w) :
    (High9 g).card≤(Finset.univ.filter (fun w : CutV u v=>3≤K.degree w)).card := by
  let emb : CutV u v ↪ W9 := ⟨Subtype.val,Subtype.val_injective⟩
  have hsub : High9 g ⊆ (Finset.univ.filter (fun w : CutV u v=>3≤K.degree w)).map emb := by
    intro w hw
    have hh := (Finset.mem_filter.mp hw).2
    have hwu : w≠u := by intro he;rw [he] at hh;omega
    have hwv : w≠v := by intro he;rw [he] at hh;omega
    let w0 : CutV u v := ⟨w,hwu,hwv⟩
    exact Finset.mem_map.mpr ⟨w0,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh.trans (hdeg w0)⟩,rfl⟩
  have hc := Finset.card_le_card hsub
  simpa only [Finset.card_map] using hc

theorem no_adjacent_unmarked_degree_two9 {g : Graph 9}
    (ha : AdmissibleT g fixed9) (hm : MinimalT g fixed9) (hh : 5≤(High9 g).card)
    {u v : W9} (hu : Unmarked u) (hv : Unmarked v)
    (hdu : degree g u=2) (hdv : degree g v=2) : g.adj u v≠true := by
  intro e
  obtain ⟨a,b,P⟩ := clean_adjacent ha hm hu hv hdu hdv e
  let K := suppressedGraph g u v a b P.ab
  let Z := fun i : Test=>({rootCut P.hu P.hv i}:Finset (CutV u v))
  have hK : ∀ i,NativePerfect K (Z i) := suppression_admissible P ha
  have hmin := suppressed_minimal P hm
  have hn : Fintype.card (CutV u v)≤8 := by have hc := cut_card_lt u v;omega
  have hbound := FourSevenQualification.original_t4_excludes_through_eight K Z hn (by intro i;simp [Z])
    (fun i=>(nativePerfect_iff_subgraphMatching K (Z i)).mp (hK i))
    (by
      intro x y hxy
      obtain ⟨i,hi⟩ := hmin x y hxy
      exact ⟨i,fun hp=>hi ((nativePerfect_iff_subgraphMatching _ _).mpr hp)⟩)
  have hhigh := retained_high_lower (g:=g) (u:=u) (v:=v) (K:=K) (by omega) (by omega) (preserved_degree P)
  omega

#print axioms clean_adjacent
#print axioms suppressed_minimal
#print axioms preserved_degree
#print axioms no_adjacent_unmarked_degree_two9
end
end LovaszMin.FourNineLocalReduction