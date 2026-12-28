import LovaszElevenG21Block0
import LovaszElevenG21Block1
import LovaszElevenG21Block2
import LovaszElevenG21Block3
import LovaszElevenG21Block4
namespace LovaszMin.ElevenPackedData
open ElevenPackedGroup ElevenPackedUpper ElevenPackedBlocks ElevenFastStats ElevenPartialClosure ElevenMasks ElevenFiniteSemantics
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem closure21 : Closed (groupEdges table21.s table21.p table21.c) table21.parts := by
  apply closed_from_rows (by decide +kernel)
  intro i hi
  change i<66 at hi
  by_cases h0:i<16
  · exact close_block_sound close21_0 i (by change 0 ≤ i ∧ i < 16;omega)
  by_cases h16:i<32
  · exact close_block_sound close21_16 i (by change 16 ≤ i ∧ i < 32;omega)
  by_cases h32:i<48
  · exact close_block_sound close21_32 i (by change 32 ≤ i ∧ i < 48;omega)
  by_cases h48:i<64
  · exact close_block_sound close21_48 i (by change 48 ≤ i ∧ i < 64;omega)
  exact close_block_sound close21_64 i (by change 64 ≤ i ∧ i < 66;omega)

theorem upper21_all : ∀ i<table21.parts.size,∀ j,i≤j→j<table21.parts.size→∃ k<table21.total,table21.lookup k=table21.parts[i]!|||table21.parts[j]! := by
  intro i hi j hij hj
  change i<66 at hi
  by_cases h0:i<16
  · exact upperblock_sound upper21_0 i (by change 0 ≤ i ∧ i < 16;omega) j hij hj
  by_cases h16:i<32
  · exact upperblock_sound upper21_16 i (by change 16 ≤ i ∧ i < 32;omega) j hij hj
  by_cases h32:i<48
  · exact upperblock_sound upper21_32 i (by change 32 ≤ i ∧ i < 48;omega) j hij hj
  by_cases h48:i<64
  · exact upperblock_sound upper21_48 i (by change 48 ≤ i ∧ i < 64;omega) j hij hj
  exact upperblock_sound upper21_64 i (by change 64 ≤ i ∧ i < 66;omega) j hij hj

theorem good21_all : ∀ i<table21.good.size,groupLow table21.s table21.p table21.c (table21.entry i).mask=(table21.entry i).low ∧ groupCount table21.s table21.p table21.c (table21.entry i).mask=(table21.entry i).count := by
  intro i hi
  change i<666 at hi
  by_cases h0:i<256
  · exact fastgood_sound good21_0 i (by omega)
  by_cases h256:i<512
  · exact fastgood_sound good21_256 i (by omega)
  exact fastgood_sound good21_512 i (by omega)

theorem bad21_all : ∀ i<table21.bad.size,groupOK table21.s table21.p table21.c (table21.bad.get i)=false := by
  intro i hi
  change i<541 at hi
  by_cases h0:i<256
  · exact fastbad_sound bad21_0 i (by omega)
  by_cases h256:i<512
  · exact fastbad_sound bad21_256 i (by omega)
  exact fastbad_sound bad21_512 i (by omega)

theorem table21Certified : Certified table21 := ⟨closure21,pairs_from_upper upper21_all,good21_all,bad21_all⟩
#print axioms table21Certified
end LovaszMin.ElevenPackedData
