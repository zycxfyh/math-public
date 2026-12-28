import LovaszFourNineContractConsequences
import LovaszFourSevenStrongAudit

/- Stronger necessary structural condition for hypothetical n9 counterexamples.
Not an order-nine exclusion. All previous objects, including contraction
and its root-collision controls, are exact archived dependencies. -/
namespace LovaszMin.FourNineAllNonrootsHigh
open FourNineReduction FourNineCNF FourNineUnique FourNineLocalReduction
open FourNineNoLowCluster FourNineSingleMid FourNineContractGeometry FourNineContractMatching FourNineContractDegree
open BasisCatalog Classical
noncomputable section

theorem fused_high_le_three {g : Graph 9} {u a b : W9} (P : CleanMid g u a b)
    (ha : AdmissibleT g fixed9) (hm : MinimalT g fixed9) : (fusedHigh P).card≤3 := by
  let K := fusedGraph g P.au P.ab
  let Z := fun i : Test=>({projectedRoot P i}:Finset (CutV u b))
  have hc := fused_card_seven P
  have hmin := fused_minimal P hm
  have h := FourSevenStrongAudit.matching_order_seven_at_most_three K Z hc (by intro i;simp [Z])
    (fun i=>(nativePerfect_iff_subgraphMatching K (Z i)).mp (fused_matching_forward P i (ha i)))
    (by
      intro x y he
      obtain ⟨i,hi⟩ := hmin x y he
      exact ⟨i,fun hp=>hi ((nativePerfect_iff_subgraphMatching _ _).mpr hp)⟩)
  exact h

theorem mid_unmarked_high_at_most_four {g : Graph 9} (ha : AdmissibleT g fixed9)
    (hm : MinimalT g fixed9) {u a b : W9} (hu : Unmarked u) (hmid : Mid g u a b) :
    (High9 g).card≤4 := by
  let P := cleanMid ha hm hu hmid
  have h1 := fused_high_loss_le_one P
  have h2 := fused_high_le_three P ha hm
  omega

theorem bad9_all_unmarked_high {g : Graph 9} (ha : AdmissibleT g fixed9)
    (hm : MinimalT g fixed9) (hh : 5≤(High9 g).card)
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
  have hcontra := mid_unmarked_high_at_most_four ha hm hu hmid
  omega

theorem original_bad9_all_nonroots_high (g : Graph 9) (ds : Fin 4→Option W9)
    (ha : AdmissibleT g ds) (hm : MinimalT g ds) (hv : 5≤(High9 g).card) :
    ∀ u : W9, (∀ i, ds i≠some u) → 3≤degree g u := by
  obtain ⟨q,hq⟩ := singleton9 ha
  rw [hq] at ha hm ⊢
  have hqin := distinct9_of_many_high ha hm hv
  obtain ⟨e,he⟩ := permutation_for_roots9 q hqin
  let G := encode e.symm (decode g)
  have hroot (i : Fin 4) : e.symm (q i)=root9 i := by rw [←he i,e.symm_apply_apply]
  have ha' : AdmissibleT G fixed9 := by
    intro i
    obtain ⟨m,hm'⟩ := ha i
    refine ⟨labelMate e m,?_⟩
    simpa [G,fixed9,hroot i] using relabel_matching e hm'
  have hm' : MinimalT G fixed9 := by
    intro a b hadj
    obtain ⟨i,hi⟩ := hm (e a) (e b) ((encode_relabel_adj e g _ _).mp hadj)
    refine ⟨i,?_⟩
    intro hp
    let H := nativeRemove (decode g) (e a) (e b)
    let Z : Finset W9 := {q i}
    have hN : NativePerfect H Z := by
      apply (pairing_transport e.symm H Z (some (e.symm (q i)))
        (by intro v; simp [Z,eq_comm])).mpr
      simpa [H,encode_remove,G,fixed9,hroot i] using hp
    have h0 := (pairing_transport (Equiv.refl W9) H Z (some (q i))
      (by intro v; simp [Z,eq_comm])).mp hN
    exact hi (by simpa [H,encode_remove,encode_decode] using h0)

  have hc := relabel_high9_card e g
  have hG : 5≤(High9 G).card := by
    change (High9 G).card=(High9 g).card at hc
    omega
  intro u hu
  have hUn : Unmarked (e.symm u) := by
    intro i heq
    have h1 := congrArg e heq
    rw [e.apply_symm_apply,he i] at h1
    exact hu i (congrArg some h1.symm)
  have hhigh := bad9_all_unmarked_high ha' hm' hG hUn
  have hdeg := degree_transport e.symm (decode g) u
  have hdeg' := degree_transport (Equiv.refl W9) (decode g) u
  change 3≤degree (encode e.symm (decode g)) (e.symm u) at hhigh
  rw [hdeg] at hhigh
  have hdeq : degree g u=nativeDegree (decode g) u := by
    simpa [encode_decode] using hdeg'
  rwa [hdeq]

#print axioms fused_high_le_three
#print axioms mid_unmarked_high_at_most_four
#print axioms bad9_all_unmarked_high
#print axioms original_bad9_all_nonroots_high
end
end LovaszMin.FourNineAllNonrootsHigh
