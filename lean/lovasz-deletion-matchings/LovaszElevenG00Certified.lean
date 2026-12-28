import LovaszElevenPackedPilot
import LovaszElevenPackedBlockPilot
import LovaszElevenG00Block0
import LovaszElevenG00Block1
import LovaszElevenG00Block2
import LovaszElevenG00Block3
import LovaszElevenG00Block4
namespace LovaszMin.ElevenPackedData
open ElevenPackedGroup ElevenPackedUpper ElevenPackedBlocks ElevenFastStats ElevenPartialClosure ElevenMasks ElevenFiniteSemantics
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem closure00 : Closed (groupEdges table00.s table00.p table00.c) table00.parts := by
  apply closed_from_rows (by decide +kernel)
  intro i hi
  change i<76 at hi
  by_cases h0:i<1
  · have he:i=0:=by omega
    subst i
    exact ⟨_,pilotClose⟩
  by_cases h1:i<9
  · exact close_block_sound close00_1 i (by change 1 ≤ i ∧ i < 9;omega)
  by_cases h9:i<25
  · exact close_block_sound close00_9 i (by change 9 ≤ i ∧ i < 25;omega)
  by_cases h25:i<41
  · exact close_block_sound close00_25 i (by change 25 ≤ i ∧ i < 41;omega)
  by_cases h41:i<57
  · exact close_block_sound close00_41 i (by change 41 ≤ i ∧ i < 57;omega)
  by_cases h57:i<73
  · exact close_block_sound close00_57 i (by change 57 ≤ i ∧ i < 73;omega)
  exact close_block_sound close00_73 i (by change 73 ≤ i ∧ i < 76;omega)

theorem upper00_all : ∀ i<table00.parts.size,∀ j,i≤j→j<table00.parts.size→∃ k<table00.total,table00.lookup k=table00.parts[i]!|||table00.parts[j]! := by
  intro i hi j hij hj
  change i<76 at hi
  by_cases h0:i<1
  · have he:i=0:=by omega
    subst i
    exact pairrow_sound pilotPair j hj
  by_cases h1:i<9
  · exact pair_block_sound pair00_1 i (by change 1 ≤ i ∧ i < 9;omega) j hj
  by_cases h9:i<25
  · exact upperblock_sound upper00_9 i (by change 9 ≤ i ∧ i < 25;omega) j hij hj
  by_cases h25:i<41
  · exact upperblock_sound upper00_25 i (by change 25 ≤ i ∧ i < 41;omega) j hij hj
  by_cases h41:i<57
  · exact upperblock_sound upper00_41 i (by change 41 ≤ i ∧ i < 57;omega) j hij hj
  by_cases h57:i<73
  · exact upperblock_sound upper00_57 i (by change 57 ≤ i ∧ i < 73;omega) j hij hj
  exact upperblock_sound upper00_73 i (by change 73 ≤ i ∧ i < 76;omega) j hij hj

theorem good00_all : ∀ i<table00.good.size,groupLow table00.s table00.p table00.c (table00.entry i).mask=(table00.entry i).low ∧ groupCount table00.s table00.p table00.c (table00.entry i).mask=(table00.entry i).count := by
  intro i hi
  change i<1218 at hi
  by_cases h0:i<1
  · exact good_sound pilotGood i (by omega)
  by_cases h1:i<33
  · exact good_sound good00_1 i (by omega)
  by_cases h33:i<289
  · exact fastgood_sound good00_33 i (by omega)
  by_cases h289:i<545
  · exact fastgood_sound good00_289 i (by omega)
  by_cases h545:i<801
  · exact fastgood_sound good00_545 i (by omega)
  by_cases h801:i<1057
  · exact fastgood_sound good00_801 i (by omega)
  exact fastgood_sound good00_1057 i (by omega)

theorem bad00_all : ∀ i<table00.bad.size,groupOK table00.s table00.p table00.c (table00.bad.get i)=false := by
  intro i hi
  change i<418 at hi
  by_cases h0:i<1
  · exact bad_sound pilotBad i (by omega)
  by_cases h1:i<33
  · exact bad_sound bad00_1 i (by omega)
  by_cases h33:i<289
  · exact fastbad_sound bad00_33 i (by omega)
  exact fastbad_sound bad00_289 i (by omega)

theorem table00Certified : Certified table00 := ⟨closure00,pairs_from_upper upper00_all,good00_all,bad00_all⟩
#print axioms table00Certified
end LovaszMin.ElevenPackedData
