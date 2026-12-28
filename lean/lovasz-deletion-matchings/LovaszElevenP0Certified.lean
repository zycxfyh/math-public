import LovaszElevenP0Block0
import LovaszElevenP0Block1
import LovaszElevenP0Block2
import LovaszElevenP0Block3
import LovaszElevenP0Block4
import LovaszElevenP0Block5
import LovaszElevenP0Block6
import LovaszElevenP0Block7
import LovaszElevenP0Block8
import LovaszElevenP0Block9
namespace LovaszMin.ElevenPackedData
open ElevenProfileBlocks ElevenRowSemantics ElevenAltSemantics ElevenResidualSemantics ElevenMasks ElevenNormalized
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem cols0_all : ∀ k<(groupEdges false false true).length,checkColumn table01 col0 k=true := by
  intro k hk
  change k<10 at hk
  by_cases h0:k<2
  · exact column_block_sound col0_0 k (by omega)
  by_cases h2:k<4
  · exact column_block_sound col0_2 k (by omega)
  by_cases h4:k<6
  · exact column_block_sound col0_4 k (by omega)
  by_cases h6:k<8
  · exact column_block_sound col0_6 k (by omega)
  exact column_block_sound col0_8 k (by omega)

theorem alts0_all : ∀ k<alt0.size,checkAlt false false table01 col0 alt0[k]! =true := by
  intro k hk
  change k<70 at hk
  by_cases h0:k<16
  · exact alt_block_sound alt0_0 k (by omega)
  by_cases h16:k<32
  · exact alt_block_sound alt0_16 k (by omega)
  by_cases h32:k<48
  · exact alt_block_sound alt0_32 k (by omega)
  by_cases h48:k<64
  · exact alt_block_sound alt0_48 k (by omega)
  exact alt_block_sound alt0_64 k (by omega)

theorem elig0_all : ∀ al<3,∀ ac<7,checkEligibility false table01 elig0 al ac=true := by
  intro al ha ac hc
  have hal:al=0∨al=1∨al=2:=by omega
  rcases hal with rfl|rfl|rfl
  · exact elig_block_sound elig0_0 ac hc
  · exact elig_block_sound elig0_1 ac hc
  · exact elig_block_sound elig0_2 ac hc

theorem residuals0_all : ∀ k<res0.size,checkResidual false false table00 table01 res0[k]! =true := by
  intro k hk
  change k<31 at hk
  by_cases h0:k<4
  · exact res_block_sound res0_0 k (by omega)
  by_cases h4:k<8
  · exact res_block_sound res0_4 k (by omega)
  by_cases h8:k<12
  · exact res_block_sound res0_8 k (by omega)
  by_cases h12:k<16
  · exact res_block_sound res0_12 k (by omega)
  by_cases h16:k<20
  · exact res_block_sound res0_16 k (by omega)
  by_cases h20:k<24
  · exact res_block_sound res0_20 k (by omega)
  by_cases h24:k<28
  · exact res_block_sound res0_24 k (by omega)
  exact res_block_sound res0_28 k (by omega)

theorem rows0_all : ∀ k<table00.good.size,∃ row,ElevenRowSemantics.checkRow table00 table01 alt0 elig0 res0 k row=true := by
  intro k hk
  change k<1218 at hk
  by_cases h0:k<128
  · exact ElevenRowSemantics.row_block_sound row0_0 k (by change 0 ≤ k ∧ k < 128;omega)
  by_cases h128:k<256
  · exact ElevenRowSemantics.row_block_sound row0_128 k (by change 128 ≤ k ∧ k < 256;omega)
  by_cases h256:k<384
  · exact ElevenRowSemantics.row_block_sound row0_256 k (by change 256 ≤ k ∧ k < 384;omega)
  by_cases h384:k<512
  · exact ElevenRowSemantics.row_block_sound row0_384 k (by change 384 ≤ k ∧ k < 512;omega)
  by_cases h512:k<640
  · exact ElevenRowSemantics.row_block_sound row0_512 k (by change 512 ≤ k ∧ k < 640;omega)
  by_cases h640:k<768
  · exact ElevenRowSemantics.row_block_sound row0_640 k (by change 640 ≤ k ∧ k < 768;omega)
  by_cases h768:k<896
  · exact ElevenRowSemantics.row_block_sound row0_768 k (by change 768 ≤ k ∧ k < 896;omega)
  by_cases h896:k<1024
  · exact ElevenRowSemantics.row_block_sound row0_896 k (by change 896 ≤ k ∧ k < 1024;omega)
  by_cases h1024:k<1152
  · exact ElevenRowSemantics.row_block_sound row0_1024 k (by change 1024 ≤ k ∧ k < 1152;omega)
  exact ElevenRowSemantics.row_block_sound row0_1152 k (by change 1152 ≤ k ∧ k < 1218;omega)

theorem profile0Certified : CertifiedRows false false table00 table01 alt0 col0 elig0 res0 :=
  ⟨cols0_all,alts0_all,elig0_all,residuals0_all,rows0_all⟩

theorem no_profile0 {G:Graph 11}{q:ElevenCount.Test→ElevenCount.W}{M:ElevenCount.Test→ElevenCount.W→ElevenCount.W}
    (h:Normalized false false G q M) : False :=
  profile_reject (A:=table00) (B:=table01) (s:=false) (p:=false) ⟨rfl,rfl,rfl⟩ ⟨rfl,rfl,rfl⟩ table00Certified table01Certified profile0Certified h
#print axioms profile0Certified
#print axioms no_profile0
end LovaszMin.ElevenPackedData
