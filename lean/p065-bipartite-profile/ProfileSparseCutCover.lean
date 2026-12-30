import ProfileCutDefectGraph
import Mathlib.Combinatorics.SimpleGraph.Clique

open scoped BigOperators Classical
open SimpleGraph
namespace SparsePartition.RealPower
noncomputable section
variable {A B : Type*} [Fintype A] [Fintype B]

/-- Exact missing-neighbor fibers of the already defined cutMissingPairs. -/
def cutMissingLeft (G : SimpleGraph (A ⊕ B)) (y : B) : Finset A :=
  Finset.univ.filter (fun x=>¬G.Adj (.inl x) (.inr y))
def cutMissingRight (G : SimpleGraph (A ⊕ B)) (x : A) : Finset B :=
  Finset.univ.filter (fun y=>¬G.Adj (.inl x) (.inr y))

lemma cutMissing_left_sum (G : SimpleGraph (A ⊕ B)) :
    (∑ y, (cutMissingLeft G y).card)=(cutMissingPairs G).card := by
  classical
  have hD := Finset.card_eq_sum_card_fiberwise (s:=cutMissingPairs G)
    (t:=(Finset.univ : Finset B)) (f:=Prod.snd) (fun _ _=>Finset.mem_univ _)
  rw [hD]
  apply Finset.sum_congr rfl
  intro y _
  let e : A↪ A×B:=⟨fun x=>(x,y),fun _ _ h=>congrArg Prod.fst h⟩
  have he : (cutMissingPairs G).filter (fun v=>v.2=y)=(cutMissingLeft G y).map e := by
    ext z
    rcases z with ⟨x,b⟩
    constructor
    · intro h
      obtain ⟨hm,hb⟩:=Finset.mem_filter.mp h
      change b=y at hb
      subst b
      exact Finset.mem_map.mpr ⟨x,by simpa [cutMissingPairs,cutMissingLeft] using hm,rfl⟩
    · intro h
      obtain ⟨u,hu,heq⟩:=Finset.mem_map.mp h
      change (u,y)=(x,b) at heq
      cases heq
      exact Finset.mem_filter.mpr ⟨by simpa [cutMissingPairs,cutMissingLeft] using hu,rfl⟩
  rw [he,Finset.card_map]

lemma cutMissing_right_sum (G : SimpleGraph (A ⊕ B)) :
    (∑ x, (cutMissingRight G x).card)=(cutMissingPairs G).card := by
  classical
  have hD := Finset.card_eq_sum_card_fiberwise (s:=cutMissingPairs G)
    (t:=(Finset.univ : Finset A)) (f:=Prod.fst) (fun _ _=>Finset.mem_univ _)
  rw [hD]
  apply Finset.sum_congr rfl
  intro x _
  let e : B↪ A×B:=⟨fun y=>(x,y),fun _ _ h=>congrArg Prod.snd h⟩
  have he : (cutMissingPairs G).filter (fun v=>v.1=x)=(cutMissingRight G x).map e := by
    ext z
    rcases z with ⟨a,y⟩
    constructor
    · intro h
      obtain ⟨hm,ha⟩:=Finset.mem_filter.mp h
      change a=x at ha
      subst a
      exact Finset.mem_map.mpr ⟨y,by simpa [cutMissingPairs,cutMissingRight] using hm,rfl⟩
    · intro h
      obtain ⟨u,hu,heq⟩:=Finset.mem_map.mp h
      change (x,u)=(a,y) at heq
      cases heq
      exact Finset.mem_filter.mpr ⟨by simpa [cutMissingPairs,cutMissingRight] using hu,rfl⟩
  rw [he,Finset.card_map]

private lemma cutMin_le_average {U : Type*} [Fintype U] [Nonempty U] (f : U→ℕ) :
    ∃ u,f u≤(∑ v,f v)/Fintype.card U := by
  classical
  obtain ⟨u,_,hu⟩:=Finset.exists_min_image (Finset.univ : Finset U) f Finset.univ_nonempty
  have hs : Fintype.card U*f u≤∑ v,f v := by
    calc
      _ = ∑ _v : U,f u := by simp
      _ ≤ _ := Finset.sum_le_sum (fun v hv=>hu v hv)
  exact ⟨u,(Nat.le_div_iff_mul_le Fintype.card_pos).mpr (by simpa [mul_comm] using hs)⟩

/-- A triangle-free graph has an actual vertex-cover certificate for all
its same-shore edges. No local-maximum cut assumption. -/
theorem cutInner_small_cover [Nonempty A] [Nonempty B]
    (G : SimpleGraph (A ⊕ B)) (ht : G.CliqueFree 3) :
    ∃ S : Finset (A ⊕ B),
      S.card≤(cutMissingPairs G).card/Fintype.card B+
        (cutMissingPairs G).card/Fintype.card A ∧
      ∀ x y,(G\completeBipartiteGraph A B).Adj x y→x∈S ∨ y∈S := by
  classical
  obtain ⟨y,hy⟩:=cutMin_le_average (fun y : B=>(cutMissingLeft G y).card)
  obtain ⟨x,hx⟩:=cutMin_le_average (fun x : A=>(cutMissingRight G x).card)
  rw [cutMissing_left_sum] at hy
  rw [cutMissing_right_sum] at hx
  let S:=(cutMissingLeft G y).disjSum (cutMissingRight G x)
  refine ⟨S,by simpa [S,Finset.card_disjSum] using Nat.add_le_add hy hx,?_⟩
  intro u v hu
  cases u with
  | inl a =>
    cases v with
    | inr b => exact (hu.2 (by simp [completeBipartiteGraph])).elim
    | inl b =>
      simp only [S,Finset.inl_mem_disjSum,cutMissingLeft,Finset.mem_filter,Finset.mem_univ,true_and]
      by_contra! hn
      have hne:=G.ne_of_adj hu.1
      have hi:=G.isIndepSet_neighborSet_of_triangleFree ht (.inr y)
      exact hi hn.1.symm hn.2.symm hne hu.1
  | inr a =>
    cases v with
    | inl b => exact (hu.2 (by simp [completeBipartiteGraph])).elim
    | inr b =>
      simp only [S,Finset.inr_mem_disjSum,cutMissingRight,Finset.mem_filter,Finset.mem_univ,true_and]
      by_contra! hn
      have hne:=G.ne_of_adj hu.1
      have hi:=G.isIndepSet_neighborSet_of_triangleFree ht (.inl x)
      exact hi hn.1 hn.2 hne hu.1

/-- Native unordered graph-edge upper bound from its actual vertex cover.
An edge incident to two selected vertices is counted just once on the left. -/
lemma cut_cover_edges_le {V : Type*} [Fintype V] (H : SimpleGraph V) (S : Finset V)
    {d : ℕ} (hcover : ∀ x y,H.Adj x y→x∈S ∨ y∈S)
    (hdegree : ∀ x∈S,H.degree x≤d) :
    H.edgeSet.ncard≤d*S.card := by
  classical
  have hsub : H.edgeFinset⊆S.biUnion (fun v=>H.incidenceFinset v) := by
    intro e
    refine Sym2.ind (fun x y he=>?_) e
    have hxy : H.Adj x y:=SimpleGraph.mem_edgeFinset.mp he
    rcases hcover x y hxy with hx|hy
    · exact Finset.mem_biUnion.mpr ⟨x,hx,
        SimpleGraph.mem_incidenceFinset.mpr (H.mk'_mem_incidenceSet_left_iff.mpr hxy)⟩
    · exact Finset.mem_biUnion.mpr ⟨y,hy,
        SimpleGraph.mem_incidenceFinset.mpr (H.mk'_mem_incidenceSet_right_iff.mpr hxy)⟩
  calc
    _=H.edgeFinset.card := cutEdge_card_native H
    _≤(S.biUnion (fun v=>H.incidenceFinset v)).card := Finset.card_le_card hsub
    _≤∑ x∈S,(H.incidenceFinset x).card := Finset.card_biUnion_le
    _≤∑ _x∈S,d := Finset.sum_le_sum (fun x hx=>by simpa using hdegree x hx)
    _=_ := by simp [mul_comm]

/-- Rounded factor-one bound. Actual graph edge ncard and degree. -/
theorem cutInner_edges_floor [Nonempty A] [Nonempty B]
    (G : SimpleGraph (A ⊕ B)) (ht : G.CliqueFree 3) {d : ℕ}
    (hdegree : ∀ x,(G\completeBipartiteGraph A B).degree x≤d) :
    (G\completeBipartiteGraph A B).edgeSet.ncard≤
      d*((cutMissingPairs G).card/Fintype.card B+(cutMissingPairs G).card/Fintype.card A) := by
  obtain ⟨S,hS,hcover⟩:=cutInner_small_cover G ht
  have hE : (G\completeBipartiteGraph A B).edgeSet.ncard≤d*S.card :=
    cut_cover_edges_le (G\completeBipartiteGraph A B) S (d:=d) hcover (fun x _=>by
      simpa only [← SimpleGraph.ncard_neighborSet] using hdegree x)
  exact hE.trans (Nat.mul_le_mul_left d hS)

#print axioms cutMissing_left_sum
#print axioms cutMissing_right_sum
#print axioms cutInner_small_cover
#print axioms cut_cover_edges_le
#print axioms cutInner_edges_floor
end
end SparsePartition.RealPower
