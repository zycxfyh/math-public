import LovaszElevenProfileWidePilot
import LovaszElevenP2Block0
import LovaszElevenP2Block1
import LovaszElevenP2Block2
import LovaszElevenP2Block3
import LovaszElevenP2Block4
import LovaszElevenP2Block5
import LovaszElevenP2Block6
import LovaszElevenP2Block7
import LovaszElevenP2Block8
import LovaszElevenP2Block9
import LovaszElevenP2Block10
import LovaszElevenP2Block11
import LovaszElevenP2Block12
namespace LovaszMin.ElevenPackedData
open ElevenProfileBlocks ElevenRowSemantics ElevenAltSemantics ElevenResidualSemantics ElevenMasks ElevenNormalized
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem cols2_all : ∀ k<(groupEdges true true true).length,checkColumn table21 col2 k=true := by
  intro k hk
  change k<14 at hk
  by_cases h0:k<1
  · exact column_block_sound col2_0 k (by omega)
  by_cases h1:k<2
  · exact column_block_sound col2_1 k (by omega)
  by_cases h2:k<3
  · exact column_block_sound col2_2 k (by omega)
  by_cases h3:k<4
  · exact column_block_sound col2_3 k (by omega)
  by_cases h4:k<5
  · exact column_block_sound col2_4 k (by omega)
  by_cases h5:k<6
  · exact column_block_sound col2_5 k (by omega)
  by_cases h6:k<7
  · exact column_block_sound col2_6 k (by omega)
  by_cases h7:k<8
  · exact column_block_sound col2_7 k (by omega)
  by_cases h8:k<9
  · exact column_block_sound col2_8 k (by omega)
  by_cases h9:k<10
  · exact column_block_sound col2_9 k (by omega)
  by_cases h10:k<11
  · exact column_block_sound col2_10 k (by omega)
  by_cases h11:k<12
  · exact column_block_sound col2_11 k (by omega)
  by_cases h12:k<13
  · exact column_block_sound col2_12 k (by omega)
  exact column_block_sound col2_13 k (by omega)

theorem alts2_all : ∀ k<alt2.size,checkAlt true true table21 col2 alt2[k]! =true := by
  intro k hk
  change k<90 at hk
  by_cases h0:k<8
  · exact alt_block_sound alt2_0 k (by omega)
  by_cases h8:k<16
  · exact alt_block_sound alt2_8 k (by omega)
  by_cases h16:k<24
  · exact alt_block_sound alt2_16 k (by omega)
  by_cases h24:k<32
  · exact alt_block_sound alt2_24 k (by omega)
  by_cases h32:k<40
  · exact alt_block_sound alt2_32 k (by omega)
  by_cases h40:k<48
  · exact alt_block_sound alt2_40 k (by omega)
  by_cases h48:k<56
  · exact alt_block_sound alt2_48 k (by omega)
  by_cases h56:k<64
  · exact alt_block_sound alt2_56 k (by omega)
  by_cases h64:k<72
  · exact alt_block_sound alt2_64 k (by omega)
  by_cases h72:k<80
  · exact alt_block_sound alt2_72 k (by omega)
  by_cases h80:k<88
  · exact alt_block_sound alt2_80 k (by omega)
  exact alt_block_sound alt2_88 k (by omega)

theorem elig2_all : ∀ al<3,∀ ac<7,checkEligibility true table21 elig2 al ac=true := by
  intro al ha ac hc
  have hal:al=0∨al=1∨al=2:=by omega
  rcases hal with rfl|rfl|rfl
  · have hac:ac=0∨ac=1∨ac=2∨ac=3∨ac=4∨ac=5∨ac=6:=by omega
    rcases hac with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact elig2_0_0
    · exact elig2_0_1
    · exact elig2_0_2
    · exact elig2_0_3
    · exact elig2_0_4
    · exact elig2_0_5
    · exact elig2_0_6
  · have hac:ac=0∨ac=1∨ac=2∨ac=3∨ac=4∨ac=5∨ac=6:=by omega
    rcases hac with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact elig2_1_0
    · exact elig2_1_1
    · exact elig2_1_2
    · exact elig2_1_3
    · exact elig2_1_4
    · exact elig2_1_5
    · exact elig2_1_6
  · have hac:ac=0∨ac=1∨ac=2∨ac=3∨ac=4∨ac=5∨ac=6:=by omega
    rcases hac with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact elig2_2_0
    · exact elig2_2_1
    · exact elig2_2_2
    · exact elig2_2_3
    · exact elig2_2_4
    · exact elig2_2_5
    · exact elig2_2_6


theorem residuals2_all : ∀ k<res2.size,checkResidual true true table20 table21 res2[k]! =true := by
  intro k hk
  change k<37 at hk
  by_cases h0:k<4
  · exact res_block_sound res2_0 k (by omega)
  by_cases h4:k<8
  · exact res_block_sound res2_4 k (by omega)
  by_cases h8:k<12
  · exact res_block_sound res2_8 k (by omega)
  by_cases h12:k<16
  · exact res_block_sound res2_12 k (by omega)
  by_cases h16:k<20
  · exact res_block_sound res2_16 k (by omega)
  by_cases h20:k<24
  · exact res_block_sound res2_20 k (by omega)
  by_cases h24:k<28
  · exact res_block_sound res2_24 k (by omega)
  by_cases h28:k<32
  · exact res_block_sound res2_28 k (by omega)
  by_cases h32:k<36
  · exact res_block_sound res2_32 k (by omega)
  exact res_block_sound res2_36 k (by omega)

theorem rows2_all : ∀ k<table20.good.size,∃ row,ElevenRowSemantics.checkRow table20 table21 alt2 elig2 res2 k row=true := by
  intro k hk
  change k<153 at hk
  by_cases h0:k<32
  · exact ElevenRowSemantics.row_block_sound row2_0 k (by change 0 ≤ k ∧ k < 32;omega)
  by_cases h32:k<96
  · exact ElevenRowSemantics.row_block_sound row2_32 k (by change 32 ≤ k ∧ k < 96;omega)
  exact ElevenRowSemantics.row_block_sound row2_96 k (by change 96 ≤ k ∧ k < 153;omega)

theorem profile2Certified : CertifiedRows true true table20 table21 alt2 col2 elig2 res2 :=
  ⟨cols2_all,alts2_all,elig2_all,residuals2_all,rows2_all⟩

theorem no_profile2 {G:Graph 11}{q:ElevenCount.Test→ElevenCount.W}{M:ElevenCount.Test→ElevenCount.W→ElevenCount.W}
    (h:Normalized true true G q M) : False :=
  profile_reject (A:=table20) (B:=table21) (s:=true) (p:=true) ⟨rfl,rfl,rfl⟩ ⟨rfl,rfl,rfl⟩ table20Certified table21Certified profile2Certified h
#print axioms profile2Certified
#print axioms no_profile2
end LovaszMin.ElevenPackedData
