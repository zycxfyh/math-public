import LovaszElevenProfilePilot
import LovaszElevenProfileScalePilot
import LovaszElevenP1Block0
import LovaszElevenP1Block1
import LovaszElevenP1Block2
import LovaszElevenP1Block3
import LovaszElevenP1Block4
import LovaszElevenP1Block5
import LovaszElevenP1Block6
import LovaszElevenP1Block7
import LovaszElevenP1Block8
import LovaszElevenP1Block9
import LovaszElevenP1Block10
import LovaszElevenP1Block11
import LovaszElevenP1Block12
import LovaszElevenP1Block13
import LovaszElevenP1Block14
import LovaszElevenP1Block15
import LovaszElevenP1Block16
import LovaszElevenP1Block17
import LovaszElevenP1Block18
import LovaszElevenP1Block19
namespace LovaszMin.ElevenPackedData
open ElevenProfileBlocks ElevenRowSemantics ElevenAltSemantics ElevenResidualSemantics ElevenMasks ElevenNormalized
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem cols1_all : ∀ k<(groupEdges true false true).length,checkColumn table11 col1 k=true := by
  intro k hk
  change k<6 at hk
  by_cases h0:k<2
  · exact column_block_sound col1_0 k (by omega)
  exact column_block_sound col1_2 k (by omega)

theorem alts1_all : ∀ k<alt1.size,checkAlt true false table11 col1 alt1[k]! =true := by
  intro k hk
  change k<90 at hk
  by_cases h0:k<8
  · exact alt_block_sound alt1_0 k (by omega)
  by_cases h8:k<24
  · exact alt_block_sound alt1_8 k (by omega)
  by_cases h24:k<40
  · exact alt_block_sound alt1_24 k (by omega)
  by_cases h40:k<56
  · exact alt_block_sound alt1_40 k (by omega)
  by_cases h56:k<72
  · exact alt_block_sound alt1_56 k (by omega)
  by_cases h72:k<88
  · exact alt_block_sound alt1_72 k (by omega)
  exact alt_block_sound alt1_88 k (by omega)

theorem elig1_all : ∀ al<3,∀ ac<7,checkEligibility true table11 elig1 al ac=true := by
  intro al ha ac hc
  have hal:al=0∨al=1∨al=2:=by omega
  rcases hal with rfl|rfl|rfl
  · exact elig_block_sound elig1_0 ac hc
  · exact elig_block_sound elig1_1 ac hc
  · exact elig_block_sound elig1_2 ac hc

theorem residuals1_all : ∀ k<res1.size,checkResidual true false table10 table11 res1[k]! =true := by
  intro k hk
  change k<56 at hk
  by_cases h0:k<4
  · exact res_block_sound res1_0 k (by omega)
  by_cases h4:k<12
  · exact res_block_sound res1_4 k (by omega)
  by_cases h12:k<20
  · exact res_block_sound res1_12 k (by omega)
  by_cases h20:k<28
  · exact res_block_sound res1_20 k (by omega)
  by_cases h28:k<36
  · exact res_block_sound res1_28 k (by omega)
  by_cases h36:k<44
  · exact res_block_sound res1_36 k (by omega)
  by_cases h44:k<52
  · exact res_block_sound res1_44 k (by omega)
  exact res_block_sound res1_52 k (by omega)

theorem rows1_all : ∀ k<table10.good.size,∃ row,ElevenRowSemantics.checkRow table10 table11 alt1 elig1 res1 k row=true := by
  intro k hk
  change k<5370 at hk
  by_cases h0:k<32
  · exact ElevenRowSemantics.row_block_sound row1_0 k (by change 0 ≤ k ∧ k < 32;omega)
  by_cases h32:k<288
  · exact ElevenRowSemantics.row_block_sound row1_32 k (by change 32 ≤ k ∧ k < 288;omega)
  by_cases h288:k<544
  · exact ElevenRowSemantics.row_block_sound row1_288 k (by change 288 ≤ k ∧ k < 544;omega)
  by_cases h544:k<800
  · exact ElevenRowSemantics.row_block_sound row1_544 k (by change 544 ≤ k ∧ k < 800;omega)
  by_cases h800:k<1056
  · exact ElevenRowSemantics.row_block_sound row1_800 k (by change 800 ≤ k ∧ k < 1056;omega)
  by_cases h1056:k<1312
  · exact ElevenRowSemantics.row_block_sound row1_1056 k (by change 1056 ≤ k ∧ k < 1312;omega)
  by_cases h1312:k<1568
  · exact ElevenRowSemantics.row_block_sound row1_1312 k (by change 1312 ≤ k ∧ k < 1568;omega)
  by_cases h1568:k<1824
  · exact ElevenRowSemantics.row_block_sound row1_1568 k (by change 1568 ≤ k ∧ k < 1824;omega)
  by_cases h1824:k<2080
  · exact ElevenRowSemantics.row_block_sound row1_1824 k (by change 1824 ≤ k ∧ k < 2080;omega)
  by_cases h2080:k<2336
  · exact ElevenRowSemantics.row_block_sound row1_2080 k (by change 2080 ≤ k ∧ k < 2336;omega)
  by_cases h2336:k<2592
  · exact ElevenRowSemantics.row_block_sound row1_2336 k (by change 2336 ≤ k ∧ k < 2592;omega)
  by_cases h2592:k<2848
  · exact ElevenRowSemantics.row_block_sound row1_2592 k (by change 2592 ≤ k ∧ k < 2848;omega)
  by_cases h2848:k<3104
  · exact ElevenRowSemantics.row_block_sound row1_2848 k (by change 2848 ≤ k ∧ k < 3104;omega)
  by_cases h3104:k<3360
  · exact ElevenRowSemantics.row_block_sound row1_3104 k (by change 3104 ≤ k ∧ k < 3360;omega)
  by_cases h3360:k<3616
  · exact ElevenRowSemantics.row_block_sound row1_3360 k (by change 3360 ≤ k ∧ k < 3616;omega)
  by_cases h3616:k<3872
  · exact ElevenRowSemantics.row_block_sound row1_3616 k (by change 3616 ≤ k ∧ k < 3872;omega)
  by_cases h3872:k<4128
  · exact ElevenRowSemantics.row_block_sound row1_3872 k (by change 3872 ≤ k ∧ k < 4128;omega)
  by_cases h4128:k<4384
  · exact ElevenRowSemantics.row_block_sound row1_4128 k (by change 4128 ≤ k ∧ k < 4384;omega)
  by_cases h4384:k<4640
  · exact ElevenRowSemantics.row_block_sound row1_4384 k (by change 4384 ≤ k ∧ k < 4640;omega)
  by_cases h4640:k<4896
  · exact ElevenRowSemantics.row_block_sound row1_4640 k (by change 4640 ≤ k ∧ k < 4896;omega)
  by_cases h4896:k<5152
  · exact ElevenRowSemantics.row_block_sound row1_4896 k (by change 4896 ≤ k ∧ k < 5152;omega)
  exact ElevenRowSemantics.row_block_sound row1_5152 k (by change 5152 ≤ k ∧ k < 5370;omega)

theorem profile1Certified : CertifiedRows true false table10 table11 alt1 col1 elig1 res1 :=
  ⟨cols1_all,alts1_all,elig1_all,residuals1_all,rows1_all⟩

theorem no_profile1 {G:Graph 11}{q:ElevenCount.Test→ElevenCount.W}{M:ElevenCount.Test→ElevenCount.W→ElevenCount.W}
    (h:Normalized true false G q M) : False :=
  profile_reject (A:=table10) (B:=table11) (s:=true) (p:=false) ⟨rfl,rfl,rfl⟩ ⟨rfl,rfl,rfl⟩ table10Certified table11Certified profile1Certified h
#print axioms profile1Certified
#print axioms no_profile1
end LovaszMin.ElevenPackedData
