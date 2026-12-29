import LovaszDenseOriginal

namespace LovaszMin.DenseColour
open Classical BasisCatalog MateEdgeCount FourGenericHierarchy FourGenericRootReduction FourSmallGeneral
open scoped BigOperators
noncomputable section

abbrev V := Fin 13
abbrev I := Fin 4
abbrev E := Sym2 V

def cap (i:I) : Nat := if i=0 then 6 else 4

/-- Exact saturation of all four forced sets. A repeated edge would
permit one occurrence to be erased while still covering all 18 edges. -/
theorem cover_exact (S:Finset E) (F:I→Finset E)
    (hs:S.card=18) (hcov:S⊆Finset.univ.biUnion F)
    (hcap:∀ i,(F i).card≤cap i) :
    (∀ i,(F i).card=cap i) ∧
    (∀ i j,i≠j→Disjoint (F i) (F j)) := by
  have hsum : (∑ i:I,cap i)=18 := by decide
  have hle := Finset.sum_le_sum (s:=Finset.univ) (fun i (_:i∈(Finset.univ:Finset I))=>hcap i)
  have hlow := (Finset.card_le_card hcov).trans Finset.card_biUnion_le
  have heq : ∑ i:I,(F i).card = ∑ i:I,cap i := by omega
  have hcard : ∀ i,(F i).card=cap i := by
    intro i
    exact (Finset.sum_eq_sum_iff_of_le (fun j (_:j∈(Finset.univ:Finset I))=>hcap j)).mp heq i (Finset.mem_univ i)
  refine ⟨hcard,?_⟩
  intro i j hij
  rw [Finset.disjoint_left]
  intro e hi hj
  let F' (k:I) := if k=i then (F k).erase e else F k
  have hcov' : S⊆Finset.univ.biUnion F' := by
    intro x hx
    obtain ⟨k,_,hk⟩:=Finset.mem_biUnion.mp (hcov hx)
    by_cases hki:k=i
    · subst k
      by_cases hxe:x=e
      · subst x
        exact Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,by simpa [F',Ne.symm hij] using hj⟩
      · exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,by simp [F',hxe,hk]⟩
    · exact Finset.mem_biUnion.mpr ⟨k,Finset.mem_univ _,by simpa [F',hki] using hk⟩
  have hle' (k:I) : (F' k).card≤(F k).card := by
    by_cases h:k=i <;> simp [F',h,Finset.card_erase_le]
  have hsum' := Finset.sum_le_sum (s:=Finset.univ) (fun k (_:k∈(Finset.univ:Finset I))=>hle' k)
  have hlow' := (Finset.card_le_card hcov').trans Finset.card_biUnion_le
  have heq' : ∑ k:I,(F' k).card = ∑ k:I,(F k).card := by omega
  have hki := (Finset.sum_eq_sum_iff_of_le (fun k (_:k∈(Finset.univ:Finset I))=>hle' k)).mp heq' i (Finset.mem_univ i)
  simp only [F',if_pos rfl,Finset.card_erase_of_mem hi] at hki
  have := hcard i
  have : 0<cap i := by unfold cap; split <;> omega
  omega

structure Coloured (g:Graph 13) (q:I→V) (M:I→V→V) : Prop where
  roots_inj : Function.Injective q
  valid : ∀ i,Matching g (some (q i)) (M i)
  unique_zero : RootUnique g (q 0) (M 0)
  other_multiple : ∀ i,i≠0→¬ RootUnique g (q i) (M i)
  edges : (decode g).edgeFinset.card=18
  cover : ∀ a b,g.adj a b=true→∃ i,¬Perfect (removeEdge g a b) (some (q i))
  degrees : ∀ v,2≤degree g v∧degree g v≤4
  nonroot_high : ∀ v,(∀ i,v≠q i)→3≤degree g v

def F (g:Graph 13) (q:I→V) (M:I→V→V) (i:I) := forcedEdges g (q i) (M i)

theorem force_exact {g:Graph 13} {q:I→V} {M:I→V→V} (H:Coloured g q M) :
    (∀ i,(F g q M i).card=cap i) ∧
    (∀ i j,i≠j→Disjoint (F g q M i) (F g q M j)) := by
  apply cover_exact _ _ H.edges
  · intro ed he
    obtain ⟨a,b⟩:=ed
    have hab:g.adj a b=true:=SimpleGraph.mem_edgeFinset.mp he
    have hn:a≠b:=by intro h; subst b; rw [g.loopless] at hab; contradiction
    rcases lt_or_gt_of_ne hn with hl|hl
    · obtain ⟨i,hforce⟩:=H.cover a b hab
      have hm:=FourGenericPrune.forced_orientation hforce (H.valid i)
      exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_image.mpr ⟨a,Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,by simpa [hm] using hl,by simpa [hm] using hforce⟩,by rw [hm]⟩⟩
    · obtain ⟨i,hforce⟩:=H.cover b a (by rwa [g.symm])
      have hm:=FourGenericPrune.forced_orientation hforce (H.valid i)
      exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_image.mpr ⟨b,Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,by simpa [hm] using hl,by simpa [hm] using hforce⟩,by rw [hm,Sym2.eq_swap]⟩⟩
  · intro i
    by_cases h:i=0
    · subst i
      simpa [cap,F,H.unique_zero] using forced_card_bound (H.valid 0)
    · simpa [cap,F,h,H.other_multiple i h] using forced_card_bound (H.valid i)

theorem force_all_zero {g:Graph 13} {q:I→V} {M:I→V→V} (H:Coloured g q M) :
    F g q M 0 = mateEdges (M 0) := by
  apply Finset.eq_of_subset_of_card_le forced_subset
  have hm:=matching_edges_card (H.valid 0)
  have h: (F g q M 0).card=6 := (force_exact H).1 0
  unfold F at h
  omega

theorem force_label {g:Graph 13} {q:I→V} {M:I→V→V} (H:Coloured g q M)
    {a b:V} (hab:g.adj a b=true) :
    ∃! i,s(a,b)∈F g q M i := by
  have hn:a≠b:=by intro he; subst b; rw [g.loopless] at hab; contradiction
  have hex:∃ i,s(a,b)∈F g q M i := by
    rcases lt_or_gt_of_ne hn with hl|hl
    · obtain ⟨i,hi⟩:=H.cover a b hab
      have hp:=FourGenericPrune.forced_orientation hi (H.valid i)
      exact ⟨i,Finset.mem_image.mpr ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa [hp] using hl,by simpa [hp] using hi⟩,by rw [hp]⟩⟩
    · obtain ⟨i,hi⟩:=H.cover b a (by rwa [g.symm])
      have hp:=FourGenericPrune.forced_orientation hi (H.valid i)
      exact ⟨i,Finset.mem_image.mpr ⟨b,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa [hp] using hl,by simpa [hp] using hi⟩,by rw [hp,Sym2.eq_swap]⟩⟩
  obtain ⟨i,hmem⟩:=hex
  refine ⟨i,hmem,?_⟩
  intro j hj
  by_contra h
  exact Finset.disjoint_left.mp ((force_exact H).2 j i h) hj hmem

theorem force_mate {g:Graph 13} {q:I→V} {M:I→V→V} (H:Coloured g q M)
    {a b:V} (hab:a≠b) {i:I} (h:s(a,b)∈F g q M i) : M i a=b :=
  (mateEdges_mem_iff (mate_involution (H.valid i)) a b hab).mp (forced_subset h)

theorem force_not_root {g:Graph 13} {q:I→V} {M:I→V→V} (H:Coloured g q M)
    {a b:V} (hab:a≠b) {i:I} (h:s(a,b)∈F g q M i) : a≠q i := by
  intro he
  have hm:=force_mate H hab h
  rw [(mate_fixed_iff (H.valid i) a).mpr he] at hm
  exact hab hm

#print axioms cover_exact
#print axioms force_exact
#print axioms force_all_zero
#print axioms force_label
#print axioms force_mate
#print axioms force_not_root
end
end LovaszMin.DenseColour
