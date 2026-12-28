import LovaszFourGenericContractionDegree
namespace LovaszMin.FourGenericLowReduction
open BasisCatalog Classical FourGenericPrune FourGenericContractionGeometry
open FourGenericContractionMatching FourGenericContractionDegree
noncomputable section
variable {n : Nat} {q : Fin 4 → Fin n}

def UnmarkedQ (q : Fin 4 → Fin n) (u : Fin n) : Prop := ∀ i,u≠q i

def rootCut {u v : (Fin n)} (hu : UnmarkedQ q u) (hv : UnmarkedQ q v) (i : (Fin 4)) :
    CutV u v := ⟨q i,(hu i).symm,(hv i).symm⟩

theorem mid_from_degree_two {g : Graph n} {u v : (Fin n)}
    (hd : degree g u=2) (he : g.adj u v=true) :
    ∃ a,Mid g u a v := by
  let S := Finset.univ.filter (fun w : (Fin n)=>g.adj u w=true)
  have hc : S.card=2 := by
    change (Finset.univ.filter (fun w : (Fin n)=>g.adj u w=true)).card=2
    rw [←FourSmall.degree_eq_filter_card]
    exact hd
  have hv : v∈S := by simp [S,he]
  obtain ⟨a,b,hab,hS⟩ := Finset.card_eq_two.mp hc
  have mem (w : (Fin n)) : g.adj u w=true ↔ w=a∨w=b := by
    have h : w∈S ↔ g.adj u w=true := by simp [S]
    rw [hS] at h
    simpa using h.symm
  have hv' : v=a∨v=b := (mem v).mp he
  rcases hv' with rfl|rfl
  · exact ⟨b,hab.symm,fun w=>(mem w).trans or_comm⟩
  · exact ⟨a,hab,mem⟩

theorem degree_one_has_leaf {g : Graph n} {v : (Fin n)} (hd : degree g v=1) :
    ∃ w : (Fin n),BasisCatalog.Leaf g v w := by
  rw [FourSmall.degree_eq_filter_card] at hd
  obtain ⟨w,hw⟩ := Finset.card_eq_one.mp hd
  refine ⟨w,?_⟩
  intro z
  have h : z∈(Finset.univ.filter fun x : (Fin n)=>g.adj v x=true)↔z=w := by
    rw [hw,Finset.mem_singleton]
  simpa using h

theorem retained_high_lower {g : Graph n} {u v : (Fin n)} {K : SimpleGraph (CutV u v)}
    (hu : degree g u<3) (hv : degree g v<3)
    (hdeg : ∀ w : CutV u v,degree g w.val≤K.degree w) :
    (FourSmallGeneral.High g).card≤(Finset.univ.filter (fun w : CutV u v=>3≤K.degree w)).card := by
  let emb : CutV u v ↪ (Fin n) := ⟨Subtype.val,Subtype.val_injective⟩
  have hsub : FourSmallGeneral.High g ⊆ (Finset.univ.filter (fun w : CutV u v=>3≤K.degree w)).map emb := by
    intro w hw
    have hh := (Finset.mem_filter.mp hw).2
    have hwu : w≠u := by intro he;rw [he] at hh;omega
    have hwv : w≠v := by intro he;rw [he] at hh;omega
    let w0 : CutV u v := ⟨w,hwu,hwv⟩
    exact Finset.mem_map.mpr ⟨w0,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh.trans (hdeg w0)⟩,rfl⟩
  have hc := Finset.card_le_card hsub
  simpa only [Finset.card_map] using hc

theorem degree_of_leaf {g : Graph n} {u v : (Fin n)} (h : Leaf g u v) :
    degree g u=1 := by
  rw [FourSmall.degree_eq_filter_card]
  have hs : Finset.univ.filter (fun w : (Fin n)=>g.adj u w=true)={v} := by
    ext w
    simpa using h w
  rw [hs]
  simp

theorem unmarked_leaf_is_isolated {g : Graph n}
    (ha : AdmissibleT g (marksQ q)) (hm : MinimalT g (marksQ q))
    {u v : (Fin n)} (hu : UnmarkedQ q u) (hl : Leaf g u v) :
    UnmarkedQ q v ∧ Leaf g v u := by
  have huv : u≠v := adj_ne ((hl v).mpr rfl)
  have hv : UnmarkedQ q v := by
    intro i he
    obtain ⟨m,hM⟩ := ha i
    have hd : marksQ q i≠some u := fun h=>hu i (Option.some.inj h).symm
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
    have hd : marksQ q i≠some u := fun h=>hu i (Option.some.inj h).symm
    have huv' := (hl _).mp (hM.2 u hd).2.2
    have hvu := mate_symm hM huv huv'
    exact hvw.symm.trans hvu
  · rintro rfl
    exact adj_symm ((hl v).mpr rfl)

theorem isolated_pair_admissible {g : Graph n}
    (ha : AdmissibleT g (marksQ q)) {u v : (Fin n)}
    (hu : UnmarkedQ q u) (hv : UnmarkedQ q v) (hl : Leaf g u v) (i : (Fin 4)) :
    NativePerfect (cutGraph g u v) {rootCut hu hv i} := by
  obtain ⟨m,hM⟩ := ha i
  have hd : marksQ q i≠some u := fun h=>hu i (Option.some.inj h).symm
  have hmate := (hl _).mp (hM.2 u hd).2.2
  have hne := adj_ne ((hl v).mpr rfl)
  exact cut_matched_pair (hu i).symm (hv i).symm hne hM hmate
    (mate_symm hM hne hmate) (cutGraph g u v) (fun _ _ h=>h)

theorem isolated_pair_minimal {g : Graph n} (hm : MinimalT g (marksQ q))
    {u v : (Fin n)} (hu : UnmarkedQ q u) (hv : UnmarkedQ q v) (hl : Leaf g u v) :
    ∀ x y : CutV u v,(cutGraph g u v).Adj x y→
      ∃ i : (Fin 4),¬NativePerfect (nativeRemove (cutGraph g u v) x y) {rootCut hu hv i} := by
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

theorem isolated_pair_preserves_degree {g : Graph n} {u v : (Fin n)}
    (hu : Leaf g u v) (hv : Leaf g v u) (w : CutV u v) :
    degree g w.val≤(cutGraph g u v).degree w := by
  let K := cutGraph g u v
  let emb : CutV u v ↪ (Fin n) := ⟨Subtype.val,Subtype.val_injective⟩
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
  rw [degree_decode_generic]
  exact hc


/-- Both low-degree cases remove exactly two actual vertices. The new
native graph has four honest singleton tests and is edge-minimal. This
does not assume or require distinctness of the retained root labels. -/
theorem low_nonroot_reduces {g : Graph n}
    (ha : AdmissibleT g (marksQ q)) (hm : MinimalT g (marksQ q))
    {u : Fin n} (hu : ∀ i,u ≠ q i) (hlo : degree g u < 3) :
    ∃ b : Fin n, ∃ K : SimpleGraph (CutV u b), ∃ z : Fin 4 → CutV u b,
      Fintype.card (CutV u b) = n-2 ∧
      (∀ i,NativePerfect K {z i}) ∧
      (∀ a c,K.Adj a c → ∃ i : Fin 4,
        ¬NativePerfect (nativeRemove K a c) {z i}) ∧
      (FourSmallGeneral.High g).card ≤
        (Finset.univ.filter (fun w : CutV u b => 3≤K.degree w)).card+1 := by
  obtain ⟨m,hM⟩ := ha 0
  have hret : marksQ q 0 ≠ some u := fun h=>hu 0 (Option.some.inj h).symm
  have hea := (hM.2 u hret).2.2
  have hpos : 1≤degree g u := by
    rw [FourSmall.degree_eq_filter_card]
    exact Finset.card_pos.mpr ⟨m u,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hea⟩⟩
  by_cases hleaf : degree g u=1
  · obtain ⟨v,hv⟩ := degree_one_has_leaf hleaf
    obtain ⟨hvU,hvl⟩ := unmarked_leaf_is_isolated ha hm hu hv
    let K := cutGraph g u v
    let z := fun i : Fin 4=>rootCut hu hvU i
    have hmin := isolated_pair_minimal hm hu hvU hv
    have hn := adj_ne ((hv v).mpr rfl)
    have hcard : Fintype.card (CutV u v)=n-2 := by
      have h := Fintype.card_congr (insertPairEquiv hn)
      simp at h
      omega
    have hdv := degree_of_leaf hvl
    have hhigh := retained_high_lower (g:=g) (u:=u) (v:=v) (K:=K)
      (by omega) (by omega) (isolated_pair_preserves_degree hv hvl)
    refine ⟨v,K,z,hcard,fun i=>isolated_pair_admissible ha hu hvU hv i,hmin,?_⟩
    omega
  · have hd : degree g u=2 := by omega
    obtain ⟨a,hmid⟩ := mid_from_degree_two hd hea
    let P := cleanMid ha hm hu hmid
    let K := fusedGraph g P.au P.ab
    let z := fun i : Fin 4=>projectedRoot P i
    refine ⟨m u,K,z,fused_card P,fun i=>fused_matching_forward P i (ha i),
      fused_minimal P hm,fused_high_loss_le_one P⟩

#print axioms isolated_pair_admissible
#print axioms isolated_pair_minimal
#print axioms isolated_pair_preserves_degree
#print axioms low_nonroot_reduces
end
end LovaszMin.FourGenericLowReduction
