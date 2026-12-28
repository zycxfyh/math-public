import LovaszFourNineContractDegree

/- Consequences of the exact contraction, through the already
qualified original four-test bound on native graphs of order <=8.
These are necessary structural constraints on a hypothetical bad
order-nine graph, not a proof that order nine is impossible. -/
namespace LovaszMin.FourNineContractConsequences
open FourNineReduction FourNineCNF FourNineUnique FourNineLocalReduction
open FourNineNoLowCluster FourNineSingleMid FourNineContractGeometry FourNineContractMatching FourNineContractDegree
open BasisCatalog Classical
noncomputable section

theorem fused_high_le_four {g : Graph 9} {u a b : W9} (P : CleanMid g u a b)
    (ha : AdmissibleT g fixed9) (hm : MinimalT g fixed9) : (fusedHigh P).card≤4 := by
  let K := fusedGraph g P.au P.ab
  let Z := fun i : Test=>({projectedRoot P i}:Finset (CutV u b))
  have hc : Fintype.card (CutV u b)≤8 := by rw [fused_card_seven P]; decide
  have hmin := fused_minimal P hm
  have h := FourSevenQualification.original_t4_excludes_through_eight K Z hc (by intro i;simp [Z])
    (fun i=>(nativePerfect_iff_subgraphMatching K (Z i)).mp (fused_matching_forward P i (ha i)))
    (by
      intro x y he
      obtain ⟨i,hi⟩ := hmin x y he
      exact ⟨i,fun hp=>hi ((nativePerfect_iff_subgraphMatching _ _).mpr hp)⟩)
  exact h

theorem mid_unmarked_high_at_most_five {g : Graph 9} (ha : AdmissibleT g fixed9)
    (hm : MinimalT g fixed9) {u a b : W9} (hu : Unmarked u) (hmid : Mid g u a b) :
    (High9 g).card≤5 := by
  let P := cleanMid ha hm hu hmid
  have h1 := fused_high_loss_le_one P
  have h2 := fused_high_le_four P ha hm
  omega

/-- In a bad order-nine graph, each nonroot with degree two has
both neighbors high, or one high and one marked leaf; no other
neighbor-degree pattern can lose enough high vertices in the exact
native seven-vertex contraction. Both orientations are retained. -/
theorem bad_mid_requires_neighbor_type {g : Graph 9} (ha : AdmissibleT g fixed9)
    (hm : MinimalT g fixed9) (hh : 5≤(High9 g).card)
    {u a b : W9} (hu : Unmarked u) (hmid : Mid g u a b) :
    (3≤degree g a ∧ 3≤degree g b) ∨
    (3≤degree g a ∧ degree g b=1 ∧ ¬Unmarked b) ∨
    (degree g a=1 ∧ ¬Unmarked a ∧ 3≤degree g b) := by
  let P := cleanMid ha hm hu hmid
  have hbound := fused_high_le_four P ha hm
  let ms := fun i=>Classical.choose (ha i)
  have hs : ∀i,Matching g (fixed9 i) (ms i) := fun i=>Classical.choose_spec (ha i)
  have hpa := degree_pos_fixed9 hs a
  have hpb := degree_pos_fixed9 hs b
  have hcontra : ¬(¬(3≤degree g a∧3≤degree g b) ∧
      (3≤degree g a→2≤degree g b) ∧ (3≤degree g b→2≤degree g a)) := by
    rintro ⟨h0,h1,h2⟩
    have hc:=fused_high_no_loss P h0 h1 h2
    omega
  by_cases hA:3≤degree g a
  · by_cases hB:3≤degree g b
    · exact Or.inl ⟨hA,hB⟩
    · have hdb : degree g b=1 := by
        by_contra h
        exact hcontra ⟨fun he=>hB he.2,fun _=>by omega,fun he=>False.elim (hB he)⟩
      exact Or.inr (Or.inl ⟨hA,hdb,fun h=>no_unmarked_leaf9 ha hm hh h hdb⟩)
  · by_cases hB:3≤degree g b
    · have hda : degree g a=1 := by
        by_contra h
        exact hcontra ⟨fun he=>hA he.1,fun he=>False.elim (hA he),fun _=>by omega⟩
      exact Or.inr (Or.inr ⟨hda,fun h=>no_unmarked_leaf9 ha hm hh h hda,hB⟩)
    · exact False.elim (hcontra ⟨fun he=>hA he.1,fun he=>False.elim (hA he),fun he=>False.elim (hB he)⟩)

theorem bad_low_requires_neighbor_type {g : Graph 9} (ha : AdmissibleT g fixed9)
    (hm : MinimalT g fixed9) (hh : 5≤(High9 g).card)
    {u a b : W9} (hu : Unmarked u) (hlow : degree g u<3) (hab : a≠b)
    (eua : g.adj u a=true) (eub : g.adj u b=true) :
    (3≤degree g a ∧ 3≤degree g b) ∨
    (3≤degree g a ∧ degree g b=1 ∧ ¬Unmarked b) ∨
    (degree g a=1 ∧ ¬Unmarked a ∧ 3≤degree g b) :=
  bad_mid_requires_neighbor_type ha hm hh hu
    (low_unmarked_two_neighbors ha hm hh hu hlow hab eua eub)

/-- The stronger order-nine structural consequence is unconditional
relative to original graph admissibility/minimality: with >=6 high
vertices, all nonroots must be high. -/
theorem high_six_all_unmarked_high {g : Graph 9} (ha : AdmissibleT g fixed9)
    (hm : MinimalT g fixed9) (hh : 6≤(High9 g).card)
    {u : W9} (hu : Unmarked u) : 3≤degree g u := by
  by_contra h
  let ms := fun i=>Classical.choose (ha i)
  have hs : ∀i,Matching g (fixed9 i) (ms i) := fun i=>Classical.choose_spec (ha i)
  have hdu : degree g u=2 := by
    have hp := degree_pos_fixed9 hs u
    have hn := no_unmarked_leaf9 ha hm (by omega) hu
    omega
  have hn : fixed9 0≠some u := fun e=>hu 0 (Option.some.inj e).symm
  have e := (hs 0).2 u hn |>.2.2
  obtain ⟨a,hmid⟩ := mid_from_degree_two hdu e
  have hcontra := mid_unmarked_high_at_most_five ha hm hu hmid
  omega

#print axioms fused_high_le_four
#print axioms mid_unmarked_high_at_most_five
#print axioms bad_mid_requires_neighbor_type
#print axioms bad_low_requires_neighbor_type
#print axioms high_six_all_unmarked_high
end
end LovaszMin.FourNineContractConsequences
