import LovaszDenseUnique
import LovaszElevenFinal

namespace LovaszMin.MateEdgeCount
open Classical BasisCatalog FourSmallGeneral FourGenericHierarchy FourGenericRootReduction
open FourGenericContractionDegree FourGenericContractionGeometry
open scoped BigOperators
noncomputable section

def DegreeFour (g:Graph 13) : Finset (Fin 13) := Finset.univ.filter (fun v=>degree g v=4)

/-- Exact degree mass for any original 13-vertex root-minimal graph
whose minimum degree is at least two and maximum degree at most four. -/
theorem degree_mass13 (g:Graph 13) (hlo:∀ v,2≤degree g v) (hhi:∀ v,degree g v≤4) :
    26+(High g).card+(DegreeFour g).card=2*(decode g).edgeFinset.card := by
  have hpoint (v:Fin 13):degree g v=
      2+(if 3≤degree g v then 1 else 0)+(if degree g v=4 then 1 else 0) := by
    have h1:=hlo v
    have h2:=hhi v
    split <;> split <;> omega
  have hs : (∑ v:Fin 13,degree g v)=
      26+(High g).card+(DegreeFour g).card := by
    calc
      _ = ∑ v:Fin 13,(2+(if 3≤degree g v then 1 else 0)+(if degree g v=4 then 1 else 0)) :=
        Finset.sum_congr rfl (fun v _=>hpoint v)
      _ = _ := by rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_boole,Finset.sum_boole]; simp [High,DegreeFour,Nat.add_assoc]
  have h := (decode g).sum_degrees_eq_twice_card_edges
  simp_rw [←degree_decode_generic] at h
  omega

/-- Native dense reduction from the original four arbitrary allowed
deletion tests, including empty/repeated initially. Every order-13
graph with ≥6 high vertices must have nine (one degree-four vertex)
or ten high vertices (no degree-four vertices), 18 actual edges,
four distinct singleton roots, and exactly one unique test.
Remaining U=1 finite cases are not discharged here. -/
theorem original_dense13_reduces (g:Graph 13) (ds:Fin 4→Option (Fin 13))
    (ha:AdmissibleT g ds) (hm:MinimalT g ds) (hh:6≤(High g).card) :
    ∃ q:Fin 4→Fin 13, ds=marksQ q ∧ Function.Injective q ∧
      (∀ v,(∀ i,v≠q i)→3≤degree g v) ∧ (∀ v,2≤degree g v∧degree g v≤4) ∧
      (decode g).edgeFinset.card=18 ∧
      (uniqueRoots g (RootSet q) (canonical g)).card=1 ∧
      (((High g).card=9∧(DegreeFour g).card=1)∨
        ((High g).card=10∧(DegreeFour g).card=0)) := by
  obtain ⟨q,hq⟩:=singleton_tests (by decide : 13%2=1) ha
  have hds:ds=marksQ q:=funext hq
  rw [hds] at ha hm
  have hhigh := no_low_of_smaller_bound (n:=13) (k:=4)
    ElevenFinal.eleven_high_at_most_four g q ha hm (by omega)
  have hqi:=four_distinct_of_no_low g q (by decide) ha hm hhigh
  have hlo:=no_marked_leaf_of_no_low g q hqi ha hm hhigh
  have hX:(RootSet q).card=4 := by
    unfold RootSet
    rw [Finset.card_image_of_injective _ hqi,Finset.card_univ,Fintype.card_fin]
  have hhi (v:Fin 13):degree g v≤4 := by
    have h:=degree_le_rootset (fun i=>ha i) hm v
    omega
  have hR := nonroot_high_lower g q hhigh
  have h9:9≤(High g).card:=by omega
  have hmass:=degree_mass13 g hlo hhi
  have hE:18≤(decode g).edgeFinset.card:=by omega
  have hmin:RootMinimal g (RootSet q):=by
    intro a b he
    obtain ⟨i,hi⟩:=hm a b he
    exact ⟨q i,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩,hi⟩
  have hcanon (r:Fin 13) (hr:r∈RootSet q):Matching g (some r) (canonical g r):=by
    obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hr
    exact canonical_matching (ha i)
  obtain ⟨_,hU,hE'⟩:=dense13_unique_exact g (RootSet q) (canonical g) hcanon hmin (by omega) hE
  refine ⟨q,hds,hqi,hhigh,fun v=>⟨hlo v,hhi v⟩,hE',hU,?_⟩
  omega

/-- The actual residual class is independent of the arbitrary native
vertex labels. This imports the original Mathlib matching predicate,
rather than requiring a user to supply a labeled graph. -/
theorem native_dense13_reduces {V:Type*}[Fintype V] (G:SimpleGraph V) (Z:Fin 4→Finset V)
    (hn:Fintype.card V=13) (hZ:∀ i,(Z i).card≤1)
    (ha:∀ i,∃ M:G.Subgraph,M.verts=(↑(Z i):Set V)ᶜ∧M.IsMatching)
    (hm:∀ a b,G.Adj a b→∃ i,¬∃ M:(nativeRemove G a b).Subgraph,
      M.verts=(↑(Z i):Set V)ᶜ∧M.IsMatching)
    (hh:6≤(Finset.univ.filter fun v=>3≤G.degree v).card):
    ∃ (e:V≃Fin 13) (q:Fin 4→Fin 13),
      (∀ i v,v∈Z i↔e v=q i)∧Function.Injective q ∧
      (∀ v,(∀ i,v≠q i)→3≤degree (encode e G) v) ∧
      (∀ v,2≤degree (encode e G) v∧degree (encode e G) v≤4) ∧
      (decode (encode e G)).edgeFinset.card=18 ∧
      (uniqueRoots (encode e G) (RootSet q) (canonical (encode e G))).card=1 ∧
      (((High (encode e G)).card=9∧(DegreeFour (encode e G)).card=1)∨
       ((High (encode e G)).card=10∧(DegreeFour (encode e G)).card=0)) := by
  let e := (Fintype.equivFin V).trans (finCongr hn)
  let ds:Fin 4→Option (Fin 13):=fun i=>Classical.choose (smallDeletion e (Z i) (hZ i))
  have hd (i) (v):v∈Z i↔ds i=some (e v):=Classical.choose_spec (smallDeletion e (Z i) (hZ i)) v
  have hA:AdmissibleT (encode e G) ds:=by
    intro i
    exact (pairing_transport e G (Z i) (ds i) (hd i)).mp ((nativePerfect_iff_subgraphMatching _ _).mpr (ha i))
  have hM:MinimalT (encode e G) ds:=by
    intro a b he
    obtain ⟨i,hi⟩:=hm (e.symm a) (e.symm b) ((encode_adj e G a b).mp he)
    refine ⟨i,fun h=>hi ((nativePerfect_iff_subgraphMatching _ _).mp ((pairing_transport e
      (nativeRemove G (e.symm a) (e.symm b)) (Z i) (ds i) (hd i)).mpr (by simpa [encode_remove] using h)))⟩
  have hdegree (v:V):degree (encode e G) (e v)=G.degree v:=by
    simpa [nativeDegree_eq_mathlib] using degree_transport e G v
  have hmap : (Finset.univ.filter (fun v=>3≤G.degree v)).map e.toEmbedding=High (encode e G):=by
    ext w
    constructor
    · intro hw
      obtain ⟨v,hv,rfl⟩:=Finset.mem_map.mp hw
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(hdegree v).symm ▸ (Finset.mem_filter.mp hv).2⟩
    · intro hw
      have h:= (Finset.mem_filter.mp hw).2
      have hh:=hdegree (e.symm w)
      rw [e.apply_symm_apply] at hh
      exact Finset.mem_map.mpr ⟨e.symm w,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh ▸ h⟩,e.apply_symm_apply w⟩
  have hcard:=congrArg Finset.card hmap
  rw [Finset.card_map] at hcard
  obtain ⟨q,hds,hi,hhigh,hdegrees,hE,hU,hshape⟩:=original_dense13_reduces (encode e G) ds hA hM (by omega)
  refine ⟨e,q,?_,hi,hhigh,hdegrees,hE,hU,hshape⟩
  intro i v
  rw [hd,hds]
  exact ⟨fun h=>(Option.some.inj h).symm,fun h=>congrArg some h.symm⟩

#print axioms degree_mass13
#print axioms original_dense13_reduces
#print axioms native_dense13_reduces
end
end LovaszMin.MateEdgeCount
