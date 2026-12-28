import LovaszFourNineAllNonrootsHigh
import LovaszFourPendantGeometry

namespace LovaszMin.FourNineStrongAudit
open Classical FourNineReduction FourNineCNF FourNineUnique FourNineLocalReduction
open FourNineAllNonrootsHigh FourPendantGeometry
noncomputable section

theorem original_bad9_min_degree_two (g : Graph 9) (ds : Test→Option W9)
    (ha : AdmissibleT g ds) (hm : MinimalT g ds) (hh : 5≤(High9 g).card) :
    ∀ u,2≤degree g u := by
  have hNon := original_bad9_all_nonroots_high g ds ha hm hh
  obtain ⟨q,hq⟩ := singleton9 ha
  rw [hq] at ha hm hNon
  have hqin := distinct9_of_many_high ha hm hh
  let ms : Fin 4→W9→W9 := fun i=>Classical.choose (ha i)
  have hM : ∀ i, Matching g (some (q i)) (ms i) := fun i=>Classical.choose_spec (ha i)
  intro u
  by_contra hn
  have hpos : 1≤degree g u := by
    obtain ⟨i,hi⟩ : ∃ i : Fin 4,q i≠u := by
      by_cases h : q 0=u
      · exact ⟨1,fun he=>(by decide : (0:Fin 4)≠1) (hqin (h.trans he.symm))⟩
      · exact ⟨0,h⟩
    have hEdge := (hM i).2 u (fun he=>hi (Option.some.inj he)) |>.2.2
    rw [FourSmall.degree_eq_filter_card]
    exact Finset.card_pos.mpr ⟨ms i u,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hEdge⟩⟩
  have hOne : degree g u=1 := by omega
  rw [FourSmall.degree_eq_filter_card] at hOne
  obtain ⟨v,hv⟩ := Finset.card_eq_one.mp hOne
  have hl : BasisCatalog.Leaf g u v := by
    intro x
    have he : x∈Finset.univ.filter (fun w=>g.adj u w=true) ↔ x∈({v}:Finset W9) := by rw [hv]
    simpa using he
  obtain ⟨hout,hshape⟩ := leaf_shapes hqin hm hM hl
  have hV := hNon v (fun i he=>hout (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,Option.some.inj he⟩))
  rcases hshape with ⟨_,hLeaf⟩|⟨a,_,hMid⟩
  · have h := leaf_degree hLeaf
    omega
  · have h := mid_degree hMid
    omega

/-- Exact native original statement for any hypothetical bad nine-vertex
graph: every vertex outside the original four deletion sets has degree
at least three, and every vertex has degree at least two. This is a
necessary structural restriction, not an exclusion or a SAT result. -/
theorem original_native_bad9_degree_structure {V : Type*} [Fintype V]
    (G : SimpleGraph V) (Z : Fin 4→Finset V)
    (hn : Fintype.card V=9) (hZ : ∀ i,(Z i).card≤1)
    (ha : ∀ i,∃ M : G.Subgraph,M.verts=(↑(Z i):Set V)ᶜ ∧ M.IsMatching)
    (hm : ∀ a b,G.Adj a b→∃ i,¬∃ M : (nativeRemove G a b).Subgraph,
       M.verts=(↑(Z i):Set V)ᶜ ∧ M.IsMatching)
    (hh : 5≤(Finset.univ.filter (fun v=>3≤G.degree v)).card) :
    (∀ v,(∀ i,v∉Z i)→3≤G.degree v) ∧ (∀ v,2≤G.degree v) := by
  classical
  let e := (Fintype.equivFin V).trans (finCongr hn)
  let ds : Fin 4→Option W9 := fun i=>Classical.choose (smallDeletion e (Z i) (hZ i))
  let g := encode e G
  have hd : ∀ i v,v∈Z i ↔ ds i=some (e v) :=
    fun i=>Classical.choose_spec (smallDeletion e (Z i) (hZ i))
  have hag : AdmissibleT g ds := by
    intro i
    exact (pairing_transport e G (Z i) (ds i) (hd i)).mp
      ((nativePerfect_iff_subgraphMatching G (Z i)).mpr (ha i))
  have hmg : MinimalT g ds := by
    intro u v he
    obtain ⟨i,hi⟩ := hm (e.symm u) (e.symm v) ((encode_adj e G u v).mp he)
    refine ⟨i,?_⟩
    intro hp
    apply hi
    apply (nativePerfect_iff_subgraphMatching _ _).mp
    apply (pairing_transport e (nativeRemove G (e.symm u) (e.symm v))
      (Z i) (ds i) (hd i)).mpr
    simpa [g,encode_remove] using hp
  have hdegree (v : V) : degree g (e v)=G.degree v := by
    simpa [g,nativeDegree_eq_mathlib] using degree_transport e G v
  have hmap : (Finset.univ.filter (fun v=>3≤G.degree v)).map e.toEmbedding=High9 g := by
    ext w
    constructor
    · intro hw
      obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hw
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
        change 3≤degree g (e v)
        rw [hdegree];exact (Finset.mem_filter.mp hv).2⟩
    · intro hw
      refine Finset.mem_map.mpr ⟨e.symm w,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,e.apply_symm_apply w⟩
      have hdg := hdegree (e.symm w)
      rw [e.apply_symm_apply] at hdg
      rw [←hdg]
      exact (Finset.mem_filter.mp hw).2
  have hc := congrArg Finset.card hmap
  rw [Finset.card_map] at hc
  have hhg : 5≤(High9 g).card := hc ▸ hh
  refine ⟨?_,?_⟩
  · intro v hv
    rw [←hdegree]
    exact original_bad9_all_nonroots_high g ds hag hmg hhg (e v)
      (fun i he=>hv i ((hd i v).mpr he))
  · intro v
    rw [←hdegree]
    exact original_bad9_min_degree_two g ds hag hmg hhg (e v)

theorem fixed_bad9_degree_structure {g : Graph 9} (ha : AdmissibleT g fixed9)
    (hm : MinimalT g fixed9) (hh : 5≤(High9 g).card) :
    (∀ u,Unmarked u→3≤degree g u) ∧ (∀ u,2≤degree g u) :=
  ⟨fun _=>bad9_all_unmarked_high ha hm hh,original_bad9_min_degree_two g fixed9 ha hm hh⟩

#check original_native_bad9_degree_structure
#print axioms original_bad9_min_degree_two
#print axioms original_native_bad9_degree_structure
#print axioms fixed_bad9_degree_structure
end
end LovaszMin.FourNineStrongAudit
