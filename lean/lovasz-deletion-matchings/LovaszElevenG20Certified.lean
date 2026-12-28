import LovaszElevenG20Block0
import LovaszElevenG20Block1
namespace LovaszMin.ElevenPackedData
open ElevenPackedGroup ElevenPackedUpper ElevenPackedBlocks ElevenFastStats ElevenPartialClosure ElevenMasks ElevenFiniteSemantics
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem closure20 : Closed (groupEdges table20.s table20.p table20.c) table20.parts := by
  apply closed_from_rows (by decide +kernel)
  intro i hi
  change i<26 at hi
  by_cases h0:i<16
  · exact close_block_sound close20_0 i (by change 0 ≤ i ∧ i < 16;omega)
  exact close_block_sound close20_16 i (by change 16 ≤ i ∧ i < 26;omega)

theorem upper20_all : ∀ i<table20.parts.size,∀ j,i≤j→j<table20.parts.size→∃ k<table20.total,table20.lookup k=table20.parts[i]!|||table20.parts[j]! := by
  intro i hi j hij hj
  change i<26 at hi
  by_cases h0:i<16
  · exact upperblock_sound upper20_0 i (by change 0 ≤ i ∧ i < 16;omega) j hij hj
  exact upperblock_sound upper20_16 i (by change 16 ≤ i ∧ i < 26;omega) j hij hj

theorem good20_all : ∀ i<table20.good.size,groupLow table20.s table20.p table20.c (table20.entry i).mask=(table20.entry i).low ∧ groupCount table20.s table20.p table20.c (table20.entry i).mask=(table20.entry i).count := by
  intro i hi
  change i<153 at hi
  exact fastgood_sound good20_0 i (by omega)

theorem bad20_all : ∀ i<table20.bad.size,groupOK table20.s table20.p table20.c (table20.bad.get i)=false := by
  intro i hi
  change i<68 at hi
  exact fastbad_sound bad20_0 i (by omega)

theorem table20Certified : Certified table20 := ⟨closure20,pairs_from_upper upper20_all,good20_all,bad20_all⟩
#print axioms table20Certified
end LovaszMin.ElevenPackedData
