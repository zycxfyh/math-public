import FCSTFourComplete
namespace IndependentFCSTFourBoundedFresh
open FCSTFour

theorem literal_original_bounded4 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {x y : V}
    (P : G.Walk x y) (hP : P.IsPath) (S T : Set V) (hST : Disjoint S T)
    (hS : ∀ v, v∈S ↔ v∈P.support) (hcard : T.ncard≤4)
    (hcover : ∀ v∈S, ∃ t∈T, G.Adj v t)
    (hdegree : ∀ t∈T, 3≤({v | v∈S ∧ G.Adj v t} : Set V).ncard) :
    ∃ Q : G.Walk x y, Q.IsPath ∧ P.length<Q.length :=
  literal_revised_ST_four P hP S T hST hS hcard hcover hdegree

#print axioms FCSTFour.splice_chain
#print axioms FCSTFour.arbitrary_path_window_detour
#print axioms FCSTFour.outside_alias_positive
#print axioms FCSTFour.longer_from_splice
#print axioms FCSTFour.outside_sides
#print axioms FCSTFour.old_middle_avoids
#print axioms FCSTFour.pairMiddle_perm
#print axioms FCSTFour.pairMiddle_chain
#print axioms FCSTFour.two_hub_reverse_detour
#print axioms FCSTFour.one_hub_insert
#print axioms FCSTFour.vertexAt_some
#print axioms FCSTFour.vertexAt_mem
#print axioms FCSTFour.vertexAt_injective
#print axioms FCSTFour.adjacent_decomp
#print axioms FCSTFour.vertexAt_adj
#print axioms FCSTFour.indexed_one_hub
#print axioms FCSTFour.indexed_two_hubs
#print axioms FCSTFour.no_mask1
#print axioms FCSTFour.no_mask2
#print axioms FCSTFour.no_mask3
#print axioms FCSTFour.no_mask4
#print axioms FCSTFour.mask5_omits_one
#print axioms FCSTFour.no_short_cover
#print axioms FCSTFour.mask6_one
#print axioms FCSTFour.mask6_four
#print axioms FCSTFour.mask7_two
#print axioms FCSTFour.mask7_one
#print axioms FCSTFour.mask7_five
#print axioms FCSTFour.short6_pair
#print axioms FCSTFour.short7_pair
#print axioms FCSTFour.twoMask_cover
#print axioms FCSTFour.twoMask_degree
#print axioms FCSTFour.twoMask_noPair
#print axioms FCSTFour.mem_pathMask
#print axioms FCSTFour.pathMask_card_eq
#print axioms FCSTFour.short_cover_hasPair
#print axioms FCSTFour.revised_ST_short
#print axioms FCSTFour.revised_ST_long_four
#print axioms FCSTFour.revised_ST_four
#print axioms FCSTFour.literal_revised_ST_four
#print axioms literal_original_bounded4
end IndependentFCSTFourBoundedFresh
