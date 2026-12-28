import LovaszElevenP0Certified
import LovaszElevenP1Certified
import LovaszElevenP2Certified
import LovaszFourSmallAudit
namespace LovaszMin.ElevenFinal
open Classical FourSmallGeneral FourGenericHierarchy ElevenNormalized ElevenPackedData
noncomputable section

/-- At order 11 every four-test edge-minimal graph under the original
matching semantics has at most four vertices of degree at least 3.
No distinct-root, nonbipartite, or connectedness premise is imposed. -/
theorem eleven_high_at_most_four (g:Graph 11)(ds:Fin 4→Option (Fin 11))
    (ha:AdmissibleT g ds)(hm:MinimalT g ds) : (High g).card≤4 := by
  by_contra! hh
  obtain ⟨s,p,G,q,M,h⟩:=normalized_of_bad g ds ha hm (by omega)
  cases s
  · have hfalse:p=false:=h.longColor rfl
    subst p
    exact no_profile0 h
  · cases p
    · exact no_profile1 h
    · exact no_profile2 h

theorem even_high_empty {n:Nat}(g:Graph n)(ds:Fin 4→Option (Fin n))
    (he:n%2=0)(ha:AdmissibleT g ds)(hm:MinimalT g ds): (High g).card=0 := by
  have h:High g=∅:=by
    ext v
    simp only [High,Finset.mem_filter,Finset.mem_univ,true_and,Finset.notMem_empty,iff_false]
    have hh:=FourSmall.even_order_degree_le_one g ds he ha hm v
    omega
  simp [h]

theorem labeled_t4_excludes_through_twelve (n:Nat)(g:Graph n)(ds:Fin 4→Option (Fin n))
    (hn:n≤12)(ha:AdmissibleT g ds)(hm:MinimalT g ds): (High g).card≤4 := by
  by_cases hn7:n≤7
  · exact FourSevenFinal.four_at_most_seven n g ds hn7 ha hm
  by_cases h9:n=9
  · subst n
    exact (SevenResidual.nine_high_at_most_three g ds ha hm).trans (by decide)
  by_cases h11:n=11
  · subst n
    exact eleven_high_at_most_four g ds ha hm
  have he:n%2=0:=by omega
  rw [even_high_empty g ds he ha hm]
  decide

/-- Native original graph theorem, including arbitrary deletion sets
of size <=1 (empty and repeated sets are genuinely allowed). -/
theorem original_t4_excludes_through_twelve {V:Type*}[Fintype V]
    (G:SimpleGraph V)(Z:Fin 4→Finset V)
    (hn:Fintype.card V≤12)(hZ:∀ i,(Z i).card≤1)
    (ha:∀ i,∃ M:G.Subgraph,M.verts=(↑(Z i):Set V)ᶜ∧M.IsMatching)
    (hm:∀ a b,G.Adj a b→∃ i,¬∃ M:(nativeRemove G a b).Subgraph,
      M.verts=(↑(Z i):Set V)ᶜ∧M.IsMatching) :
    (Finset.univ.filter fun v=>3≤G.degree v).card≤4 :=
  native_bound_of_labeled (fun g ds ha hm=>labeled_t4_excludes_through_twelve (Fintype.card V) g ds hn ha hm)
    G Z rfl hZ ha hm

/-- The original r=1,t=4 bound would say at most four degree>=3 vertices.
A counterexample is an edge-minimal admissible graph, nonbipartite,
with strictly more than four high-degree vertices. -/
def CounterexampleAt (n:Nat) : Prop :=
  ∃ (G:SimpleGraph (Fin n)) (Z:Fin 4→Finset (Fin n)),
    (∀ i,(Z i).card≤1) ∧
    (∀ i,∃ M:G.Subgraph,M.verts=(↑(Z i):Set (Fin n))ᶜ∧M.IsMatching) ∧
    (∀ a b,G.Adj a b→∃ i,¬∃ M:(nativeRemove G a b).Subgraph,
       M.verts=(↑(Z i):Set (Fin n))ᶜ∧M.IsMatching) ∧
    ¬NativeBipartite G ∧
    4<(Finset.univ.filter fun v=>3≤G.degree v).card

/-- Exact minimum order, not merely an upper bound or a conditional SAT
statement. Uses existing independently verified 13-vertex explicit witness. -/
theorem minimum_counterexample_order : IsLeast {n:Nat| CounterexampleAt n} 13 := by
  refine ⟨FourQualification.original_t4_exists_thirteen,?_⟩
  intro n hn
  obtain ⟨G,Z,hZ,ha,hm,_,hh⟩:=hn
  by_contra! hbad
  have hbound:=original_t4_excludes_through_twelve G Z (by simp;omega) hZ ha hm
  omega

#print axioms eleven_high_at_most_four
#print axioms labeled_t4_excludes_through_twelve
#print axioms original_t4_excludes_through_twelve
#print axioms minimum_counterexample_order
end
end LovaszMin.ElevenFinal

namespace LovaszMin.ElevenFinalControls
open ElevenPackedData ElevenPackedGroup ElevenPartialClosure ElevenMasks ElevenAltSemantics ElevenResidualSemantics ElevenRowSemantics
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

theorem reject_wrong_pair_index : checkPairRow table10 0 #[0,8818,9607,6772,7347,10163,8027,9479,5657,8972,9761,5851,7596,8276,6106,9916,7101,8374,6412,9194,7218,7784,5392,8839,9628,6793,7368,10177,8048,9493,5413,8857,9646,5888,6143,9934,6449,9212,5450,7412,8092,5710,6171,8415,6477,7825,5503,9706,6862,8128,5747,9817,5941,8332,6513,7274,5572,8943,6906,7478,5794,9046,5985,7670,6237,7175,5371,8819,9608,6773,7348,10164,8028,9480,5658,8973,9762,5852,7597,8277,6107,9917,7102,8375,6413,9195,7219,7785,5372,8820,9609,6774,7349,10165,8029,9481,5415,8859,9648,5452,7414,8094,5505,9708,6864,8130,5574,8945,6908,7480,5374,8822,9611,5855,6110,9920,6416,9198,5395,8842,9631,5454,6175,6481,5507,9710,5945,6517,5576,8947,5989,6241,5377,7354,8034,5663,6113,8381,6419,7791,5398,7374,8054,5419,6149,6455,5510,8135,5753,6520,5579,7485,5800,6244,5381,9618,6782,8038,5667,9771,5861,8286,6423,7228,5402,9638,6802,8058,5423,9656,5897,6459,5460,8102,5719,6487,5583,6916,5804,5995,5386,8833,6787,7362,5672,8986,5866,7610,6121,7115,5407,8853,6807,7382,5428,8871,5902,6157,5465,7426,5724,6185,5518,6876,5761,5955]=false := by decide +kernel
theorem reject_wrong_closure_transition : checkCloseRow (groupEdges true false false) table10.parts 0 #[0,88,110,132,154,180,22,30,38,46,56,8,11,14,18,3,4,6,1,2]=false := by decide +kernel
theorem reject_empty_alternate_mate : checkAlt true false table11 col1 {alt1[0]! with mateCode:=0}=false := by decide +kernel
theorem reject_flipped_column_bit : checkColumn table11 (col1.set! 0 (col1[0]! ^^^ 1)) 0=false := by decide +kernel
theorem reject_empty_residual_cases : checkResidual true false table10 table11 {res1[0]! with cases:=#[]}=false := by decide +kernel
theorem reject_uncovered_compatible_row : ElevenRowSemantics.checkRow table10 table11 alt1 elig1 res1 0 ⟨0,0,0,0⟩=false := by decide +kernel

#print axioms reject_wrong_pair_index
#print axioms reject_wrong_closure_transition
#print axioms reject_empty_alternate_mate
#print axioms reject_flipped_column_bit
#print axioms reject_empty_residual_cases
#print axioms reject_uncovered_compatible_row
end LovaszMin.ElevenFinalControls
