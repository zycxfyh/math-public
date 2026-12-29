import LovaszForcedEdgeCount

namespace LovaszMin.MateEdgeCount
open Classical BasisCatalog
open scoped BigOperators
noncomputable section

def uniqueRoots (g:Graph 13) (X:Finset (Fin 13)) (M:Fin 13→Fin 13→Fin 13) :=
    X.filter (fun r=>RootUnique g r (M r))

/-- Summation of actual forced-edge bounds, with separate cardinal
counts for unique and nonunique tests. -/
theorem forced_total_bound (g:Graph 13) (X:Finset (Fin 13)) (M:Fin 13→Fin 13→Fin 13)
    (hm:∀ r∈X,Matching g (some r) (M r)) (hmin:RootMinimal g X) :
    (decode g).edgeFinset.card≤4*X.card+2*(uniqueRoots g X M).card := by
  have hcov:=Finset.card_le_card (forced_family_cover X hmin M hm)
  have hsum : (X.biUnion (fun r=>forcedEdges g r (M r))).card≤
      ∑ r∈X,(4+2*(if RootUnique g r (M r) then 1 else 0)) := by
    refine Finset.card_biUnion_le.trans (Finset.sum_le_sum ?_)
    intro r hr
    have h:=forced_card_bound (hm r hr)
    by_cases he:RootUnique g r (M r) <;> simpa [he] using h
  have h:=hcov.trans hsum
  rw [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_boole] at h
  exact h.trans (by simp [uniqueRoots,Nat.mul_comm])

/-- At most four distinct singleton roots: if at least two are unique
and every pair of unique matchings shares ≥4 unordered edges, the
actual forced-edge union has size ≤16. -/
theorem large_unique_overlap_bound (g:Graph 13) (X:Finset (Fin 13)) (M:Fin 13→Fin 13→Fin 13)
    (hm:∀ r∈X,Matching g (some r) (M r)) (hmin:RootMinimal g X)
    (hX:X.card≤4) (hU:2≤(uniqueRoots g X M).card)
    (hshare:∀ a b,a∈uniqueRoots g X M→b∈uniqueRoots g X M→a≠b→
      4≤(mateEdges (M a)∩mateEdges (M b)).card) :
    (decode g).edgeFinset.card≤16 := by
  let U:=uniqueRoots g X M
  change 2≤U.card at hU
  have hsub:U⊆X:= fun v hv=>(Finset.mem_filter.mp hv).1
  obtain ⟨a,ha⟩:=Finset.card_pos.mp (show 0<U.card by omega)
  let B := mateEdges (M a)
  let Y:=U.erase a
  let Z:=X\U
  have hBcard:B.card=6:=by
    have h:=matching_edges_card (hm a (hsub ha))
    change 2*B.card=13-1 at h
    omega
  have hYcard:Y.card=U.card-1:=Finset.card_erase_of_mem ha
  have hZcard:Z.card=X.card-U.card:=Finset.card_sdiff_of_subset hsub
  have hUle:=Finset.card_le_card hsub
  have hYextra (v) (hv:v∈Y) : (mateEdges (M v)\B).card≤2 := by
    have hvU: v∈U:=(Finset.mem_erase.mp hv).2
    have hne:v≠a:=(Finset.mem_erase.mp hv).1
    have hh:=hshare v a hvU ha hne
    have hc:=matching_edges_card (hm v (hsub hvU))
    have he := Finset.card_inter_add_card_sdiff (mateEdges (M v)) B
    change (mateEdges (M v)∩mateEdges (M a)).card+(mateEdges (M v)\B).card=(mateEdges (M v)).card at he
    omega
  have hZforce (v) (hv:v∈Z) : (forcedEdges g v (M v)).card≤4 := by
    obtain ⟨hvX,hvU⟩:=Finset.mem_sdiff.mp hv
    have hn:¬RootUnique g v (M v):=fun h=>hvU (Finset.mem_filter.mpr ⟨hvX,h⟩)
    simpa [hn] using forced_card_bound (hm v hvX)
  have hcover : (decode g).edgeFinset⊆(B∪Y.biUnion (fun v=>mateEdges (M v)\B))∪Z.biUnion (fun v=>forcedEdges g v (M v)) := by
    intro ed hed
    obtain ⟨v,hv,he⟩:=Finset.mem_biUnion.mp (forced_family_cover X hmin M hm hed)
    by_cases hvU:v∈U
    · have hh := forced_subset he
      by_cases hvA:v=a
      · subst v
        exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl hh)))
      · by_cases hB:ed∈B
        · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl hB)))
        · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr
            (Finset.mem_biUnion.mpr ⟨v,Finset.mem_erase.mpr ⟨hvA,hvU⟩,Finset.mem_sdiff.mpr ⟨hh,hB⟩⟩))))
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr ⟨v,Finset.mem_sdiff.mpr ⟨hv,hvU⟩,he⟩))
  have hYsum : (Y.biUnion (fun v=>mateEdges (M v)\B)).card≤Y.card*2 := by
    exact Finset.card_biUnion_le.trans ((Finset.sum_le_sum hYextra).trans (by simp))
  have hZsum : (Z.biUnion (fun v=>forcedEdges g v (M v))).card≤Z.card*4 := by
    exact Finset.card_biUnion_le.trans ((Finset.sum_le_sum hZforce).trans (by simp))
  have hcov:=(Finset.card_le_card hcover).trans (Finset.card_union_le _ _)
  have hcov2:=Finset.card_union_le B (Y.biUnion (fun v=>mateEdges (M v)\B))
  change 2≤U.card at hU
  omega

/-- A dense 13-vertex root-minimal graph with at most four distinct
singleton tests has precisely four distinct roots, exactly one
unique deletion matching, and exactly 18 edges. This is an original
structural reduction to the remaining U=1 branch, not a claim that
that branch is empty. -/
theorem dense13_unique_exact (g:Graph 13) (X:Finset (Fin 13)) (M:Fin 13→Fin 13→Fin 13)
    (hm:∀ r∈X,Matching g (some r) (M r)) (hmin:RootMinimal g X)
    (hX:X.card≤4) (hdense:18≤(decode g).edgeFinset.card) :
    X.card=4 ∧ (uniqueRoots g X M).card=1 ∧ (decode g).edgeFinset.card=18 := by
  let U:=uniqueRoots g X M
  have hsmall : U.card≤1 := by
    by_contra hn
    have h2:2≤U.card:=by omega
    by_cases hpair:∃ a b,a∈U∧b∈U∧a≠b∧(mateEdges (M a)∩mateEdges (M b)).card≤3
    · obtain ⟨a,b,ha,hb,hab,hc⟩:=hpair
      obtain ⟨haX,hua⟩:=Finset.mem_filter.mp ha
      obtain ⟨hbX,hub⟩:=Finset.mem_filter.mp hb
      have h:=two_unique_edge_bound X hmin M hm a b haX hbX hab hua hub
      dsimp only at h
      let c := (mateEdges (M a)∩mateEdges (M b)).card
      have hn : (X.card-2)*(c+1)≤2*(c+1) :=
        Nat.mul_le_mul_right _ (by omega)
      change (decode g).edgeFinset.card≤12-c+(X.card-2)*(c+1) at h
      change c≤3 at hc
      omega
    · have hshare (a b) (ha:a∈U) (hb:b∈U) (hne:a≠b):
        4≤(mateEdges (M a)∩mateEdges (M b)).card := by
        by_contra hh
        exact hpair ⟨a,b,ha,hb,hne,by omega⟩
      have h:=large_unique_overlap_bound g X M hm hmin hX h2 hshare
      omega
  have htot:=forced_total_bound g X M hm hmin
  change (decode g).edgeFinset.card≤4*X.card+2*U.card at htot
  change X.card=4∧U.card=1∧(decode g).edgeFinset.card=18
  omega

#print axioms forced_total_bound
#print axioms large_unique_overlap_bound
#print axioms dense13_unique_exact
end
end LovaszMin.MateEdgeCount
