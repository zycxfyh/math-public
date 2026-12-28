import LovaszElevenG01Block0
import LovaszElevenG01Block1
namespace LovaszMin.ElevenPackedData
open ElevenPackedGroup ElevenPackedUpper ElevenPackedBlocks ElevenFastStats ElevenPartialClosure ElevenMasks ElevenFiniteSemantics
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem closure01 : Closed (groupEdges table01.s table01.p table01.c) table01.parts := by
  apply closed_from_rows (by decide +kernel)
  intro i hi
  change i<26 at hi
  by_cases h0:i<16
  · exact close_block_sound close01_0 i (by change 0 ≤ i ∧ i < 16;omega)
  exact close_block_sound close01_16 i (by change 16 ≤ i ∧ i < 26;omega)

theorem upper01_all : ∀ i<table01.parts.size,∀ j,i≤j→j<table01.parts.size→∃ k<table01.total,table01.lookup k=table01.parts[i]!|||table01.parts[j]! := by
  intro i hi j hij hj
  change i<26 at hi
  by_cases h0:i<16
  · exact upperblock_sound upper01_0 i (by change 0 ≤ i ∧ i < 16;omega) j hij hj
  exact upperblock_sound upper01_16 i (by change 16 ≤ i ∧ i < 26;omega) j hij hj

theorem good01_all : ∀ i<table01.good.size,groupLow table01.s table01.p table01.c (table01.entry i).mask=(table01.entry i).low ∧ groupCount table01.s table01.p table01.c (table01.entry i).mask=(table01.entry i).count := by
  intro i hi
  change i<210 at hi
  exact fastgood_sound good01_0 i (by omega)

theorem bad01_all : ∀ i<table01.bad.size,groupOK table01.s table01.p table01.c (table01.bad.get i)=false := by
  intro i hi
  change i<11 at hi
  exact fastbad_sound bad01_0 i (by omega)

theorem table01Certified : Certified table01 := ⟨closure01,pairs_from_upper upper01_all,good01_all,bad01_all⟩
#print axioms table01Certified
end LovaszMin.ElevenPackedData
