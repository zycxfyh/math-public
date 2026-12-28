import LovaszFourNineLocalReduction
import LovaszFourNineCycleCuts

/- UNCOMPILED incremental structure. An unmarked leaf belongs to
an isolated unmarked K2: every selected matching must pair that leaf
with its sole neighbor, and edge-minimality forbids any other edge at
the neighbor. Removing the K2 preserves each original test, edge
minimality and all high vertices. The already-verified <=8 bound
therefore excludes it in a hypothetical bad order9 graph. Combined
with the clean degree-two suppression, all low nonroot vertices form
an independent set. This is ten direct ternary Boolean clauses in
the fixed roots 0..3 formulation, preserving the same original scope.
No graph search or solver. -/
namespace LovaszMin.FourNineNoLowCluster
open FourNineReduction FourNineCNF FourNineSorted FourNineUnique FourNineUniqueCNF
open FourNineLocalReduction FourNineFirstThree FourNinePairProfiles FourNineCycleCuts
open BasisCatalog
open Std.Sat
open Classical
noncomputable section

theorem degree_of_leaf {g : Graph 9} {u v : W9} (h : Leaf g u v) :
    degree g u=1 := by
  rw [FourSmall.degree_eq_filter_card]
  have hs : Finset.univ.filter (fun w : W9=>g.adj u w=true)={v} := by
    ext w
    simpa using h w
  rw [hs]
  simp

theorem unmarked_leaf_is_isolated {g : Graph 9}
    (ha : AdmissibleT g fixed9) (hm : MinimalT g fixed9)
    {u v : W9} (hu : Unmarked u) (hl : Leaf g u v) :
    Unmarked v ∧ Leaf g v u := by
  have huv : u≠v := adj_ne ((hl v).mpr rfl)
  have hv : Unmarked v := by
    intro i he
    obtain ⟨m,hM⟩ := ha i
    have hd : fixed9 i≠some u := fun h=>hu i (Option.some.inj h).symm
    have hmate := (hl _).mp (hM.2 u hd).2.2
    have hp := (hM.2 u hd).1
    rw [hmate,he] at hp
    exact hp rfl
  refine ⟨hv,?_⟩
  intro w
  constructor
  · intro he
    obtain ⟨i,hi⟩ := hm v w he
    obtain ⟨m,hM⟩ := ha i
    have hvw := forced_orientation hi hM
    have hd : fixed9 i≠some u := fun h=>hu i (Option.some.inj h).symm
    have huv' := (hl _).mp (hM.2 u hd).2.2
    have hvu := mate_symm hM huv huv'
    exact hvw.symm.trans hvu
  · rintro rfl
    exact adj_symm ((hl v).mpr rfl)

theorem isolated_pair_admissible {g : Graph 9}
    (ha : AdmissibleT g fixed9) {u v : W9}
    (hu : Unmarked u) (hv : Unmarked v) (hl : Leaf g u v) (i : Test) :
    NativePerfect (cutGraph g u v) {rootCut hu hv i} := by
  obtain ⟨m,hM⟩ := ha i
  have hd : fixed9 i≠some u := fun h=>hu i (Option.some.inj h).symm
  have hmate := (hl _).mp (hM.2 u hd).2.2
  have hne := adj_ne ((hl v).mpr rfl)
  exact cut_matched_pair (hu i).symm (hv i).symm hne hM hmate
    (mate_symm hM hne hmate) (cutGraph g u v) (fun _ _ h=>h)

theorem isolated_pair_minimal {g : Graph 9} (hm : MinimalT g fixed9)
    {u v : W9} (hu : Unmarked u) (hv : Unmarked v) (hl : Leaf g u v) :
    ∀ x y : CutV u v,(cutGraph g u v).Adj x y→
      ∃ i : Test,¬NativePerfect (nativeRemove (cutGraph g u v) x y) {rootCut hu hv i} := by
  intro x y he
  obtain ⟨i,hi⟩ := hm x.val y.val he
  refine ⟨i,?_⟩
  rintro ⟨R,hR⟩
  let g' := removeEdge g x.val y.val
  have euv' : g'.adj u v=true := by
    simpa [g',removeEdge,x.property.1.symm,y.property.1.symm] using (hl v).mpr rfl
  have keep (s t : CutV u v) (hst : R s t) : g'.adj s.val t.val=true := by
    have h := (hR.2.1 _ _ hst).2.2
    simp [nativeRemove,cutGraph,g',removeEdge,Subtype.ext_iff] at h ⊢
    tauto
  exact hi (decode_perfect (forward_add_pair hR euv' keep))

theorem isolated_pair_preserves_degree {g : Graph 9} {u v : W9}
    (hu : Leaf g u v) (hv : Leaf g v u) (w : CutV u v) :
    degree g w.val≤(cutGraph g u v).degree w := by
  let K := cutGraph g u v
  let emb : CutV u v ↪ W9 := ⟨Subtype.val,Subtype.val_injective⟩
  have hsub : (decode g).neighborFinset w.val ⊆ (K.neighborFinset w).map emb := by
    intro z hz
    have he : g.adj w.val z=true := ((decode g).mem_neighborFinset w.val z).mp hz
    have hzu : z≠u := by
      intro hh
      have hm : g.adj u w.val=true := by simpa [hh] using adj_symm he
      exact w.property.2 ((hu _).mp hm)
    have hzv : z≠v := by
      intro hh
      have hm : g.adj v w.val=true := by simpa [hh] using adj_symm he
      exact w.property.1 ((hv _).mp hm)
    let z0 : CutV u v := ⟨z,hzu,hzv⟩
    exact Finset.mem_map.mpr ⟨z0,(K.mem_neighborFinset w z0).mpr he,rfl⟩
  have hc := Finset.card_le_card hsub
  rw [Finset.card_map] at hc
  change (decode g).degree w.val ≤ K.degree w at hc
  rw [degree_decode9]
  exact hc

theorem no_unmarked_leaf9 {g : Graph 9} (ha : AdmissibleT g fixed9)
    (hm : MinimalT g fixed9) (hh : 5≤(High9 g).card)
    {u : W9} (hu : Unmarked u) : degree g u≠1 := by
  intro hd
  obtain ⟨v,hv⟩ := degree_one_has_leaf hd
  obtain ⟨hvU,hvl⟩ := unmarked_leaf_is_isolated ha hm hu hv
  let K := cutGraph g u v
  let Z := fun i : Test=>({rootCut hu hvU i}:Finset (CutV u v))
  have hmin := isolated_pair_minimal hm hu hvU hv
  have hcard : Fintype.card (CutV u v)≤8 := by have hc:=cut_card_lt u v;omega
  have hbound := FourSevenQualification.original_t4_excludes_through_eight K Z hcard
    (by intro i;simp [Z])
    (fun i=>(nativePerfect_iff_subgraphMatching K (Z i)).mp
       (isolated_pair_admissible ha hu hvU hv i))
    (by
      intro x y he
      obtain ⟨i,hi⟩ := hmin x y he
      exact ⟨i,fun hp=>hi ((nativePerfect_iff_subgraphMatching _ _).mpr hp)⟩)
  have hdv := degree_of_leaf hvl
  have hhigh := retained_high_lower (g:=g) (u:=u) (v:=v) (K:=K)
    (by omega) (by omega) (isolated_pair_preserves_degree hv hvl)
  omega

theorem low_unmarked_independent {g : Graph 9}
    (ha : AdmissibleT g fixed9) (hm : MinimalT g fixed9) (hh : 5≤(High9 g).card)
    {u v : W9} (hu : Unmarked u) (hv : Unmarked v)
    (hdu : degree g u<3) (hdv : degree g v<3) : g.adj u v≠true := by
  let ms := fun i=>Classical.choose (ha i)
  have hs : ∀i,Matching g (fixed9 i) (ms i) := fun i=>Classical.choose_spec (ha i)
  have hp := degree_pos_fixed9 hs
  exact no_adjacent_unmarked_degree_two9 ha hm hh hu hv
    (by have h:=no_unmarked_leaf9 ha hm hh hu;have h2:=hp u;omega)
    (by have h:=no_unmarked_leaf9 ha hm hh hv;have h2:=hp v;omega)

theorem unmarked_of_nonroot_label (u : W9) (h : 4≤u.val) : Unmarked u := by
  intro i he
  have hv := congrArg Fin.val he
  change u.val = i.val at hv
  have hi := i.isLt
  omega

def lowIndependentClauses : Form :=
  (canonicalEdges.filter fun p=>decide (4≤p.1.val∧4≤p.2.val)).map
    fun (u,v)=>[neg (.edge u v),pos (.high u),pos (.high v)]

def typedIndependent : CNF Atom := ⟨(lowIndependentClauses.map CNF.Clause.ofLiterals).toArray⟩

theorem independentClauses_ok (g : Graph 9) (ha : AdmissibleT g fixed9)
    (hm : MinimalT g fixed9) (hh : 5≤(High9 g).card) :
    ok (valuation g) lowIndependentClauses := by
  intro c hc
  obtain ⟨⟨u,v⟩,huv,rfl⟩ := List.mem_map.mp hc
  have hnon : 4≤u.val ∧ 4≤v.val := by simpa using (List.mem_filter.mp huv).2
  by_cases hu : 3≤degree g u
  · exact ⟨pos (.high u),by simp,(value_high _ _).mpr hu⟩
  by_cases hv : 3≤degree g v
  · exact ⟨pos (.high v),by simp,(value_high _ _).mpr hv⟩
  · have hne := low_unmarked_independent ha hm hh (unmarked_of_nonroot_label u hnon.1)
      (unmarked_of_nonroot_label v hnon.2) (by omega) (by omega)
    exact ⟨neg (.edge u v),by simp,neg_of_not_true (fun h=>hne ((value_edge _ _ _).mp h))⟩

theorem typedIndependent_eval (g : Graph 9) (ha : AdmissibleT g fixed9)
    (hm : MinimalT g fixed9) (hh : 5≤(High9 g).card) :
    typedIndependent.eval (valuation g)=true := by
  change CNF.Sat (valuation g) typedIndependent
  apply CNF.sat_of_all_mem_sat
  intro c hc
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp (List.mem_toArray.mp (CNF.Internal.mem_iff.mp hc))
  obtain ⟨x,hx,hv⟩ := independentClauses_ok g ha hm hh l hl
  exact CNF.Clause.sat_iff_exists_mem_eq.mpr ⟨x,by simpa [←CNF.Clause.mem_literals_iff] using hx,hv⟩

def localStrongProfileCNF (p : Fin 3) : CNF Nat :=
  strongProfileCNF p ++ CNF.relabel number typedIndependent

theorem original_bad9_to_local_profileSAT (g : Graph 9) (ds : Test→Option W9)
    (ha : AdmissibleT g ds) (hm : MinimalT g ds) (hv : 5≤(High9 g).card) :
    ∃ (p : Fin 3) (a : Nat→Bool),(localStrongProfileCNF p).eval a=true := by
  obtain ⟨p,G,haG,hmG,hvG,⟨ms,hs,hu⟩,hp⟩ := original_bad9_to_pair_profile g ds ha hm hv
  refine ⟨p,extAssign G ms,?_⟩
  rw [localStrongProfileCNF,CNF.eval_append,strongProfileCNF,CNF.eval_append,
    profileCNF,CNF.eval_append,CNF.eval_append,cnf,
    CNF.eval_relabel,CNF.eval_relabel,CNF.eval_relabel,CNF.eval_relabel,
    extAssign_base G ms,extAssign_all G ms,
    typed_eval_of_ok _ (actual_bad_fixed_ok G haG hmG hvG),
    typedFirstExtra_eval G ms hu,unitPM_ok G ms p hp,
    typedCycleCuts_eval p (hu 0 (by decide)) hp,typedIndependent_eval G haG hmG hvG]
  rfl

theorem original9_of_all_local_profiles_unsat
    (h : ∀ p : Fin 3,(localStrongProfileCNF p).Unsat)
    (g : Graph 9) (ds : Test→Option W9) (ha : AdmissibleT g ds)
    (hm : MinimalT g ds) : (High9 g).card≤4 := by
  by_contra hn
  obtain ⟨p,a,ha'⟩ := original_bad9_to_local_profileSAT g ds ha hm (by omega)
  rw [h p a] at ha'
  contradiction

#print axioms unmarked_leaf_is_isolated
#print axioms isolated_pair_minimal
#print axioms no_unmarked_leaf9
#print axioms low_unmarked_independent
#print axioms original_bad9_to_local_profileSAT
#print axioms original9_of_all_local_profiles_unsat
end
end LovaszMin.FourNineNoLowCluster