import LovaszElevenG11Block0
namespace LovaszMin.ElevenPackedData
open ElevenPackedGroup ElevenPackedUpper ElevenPackedBlocks ElevenFastStats ElevenPartialClosure ElevenMasks ElevenFiniteSemantics
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem closure11 : Closed (groupEdges table11.s table11.p table11.c) table11.parts := by
  apply closed_from_rows (by decide +kernel)
  intro i hi
  change i<10 at hi
  exact close_block_sound close11_0 i (by change 0 ≤ i ∧ i < 10;omega)

theorem upper11_all : ∀ i<table11.parts.size,∀ j,i≤j→j<table11.parts.size→∃ k<table11.total,table11.lookup k=table11.parts[i]!|||table11.parts[j]! := by
  intro i hi j hij hj
  change i<10 at hi
  exact upperblock_sound upper11_0 i (by change 0 ≤ i ∧ i < 10;omega) j hij hj

theorem good11_all : ∀ i<table11.good.size,groupLow table11.s table11.p table11.c (table11.entry i).mask=(table11.entry i).low ∧ groupCount table11.s table11.p table11.c (table11.entry i).mask=(table11.entry i).count := by
  intro i hi
  change i<36 at hi
  exact fastgood_sound good11_0 i (by omega)

theorem bad11_all : ∀ i<table11.bad.size,groupOK table11.s table11.p table11.c (table11.bad.get i)=false := by
  intro i hi
  change i<1 at hi
  exact fastbad_sound bad11_0 i (by omega)

theorem table11Certified : Certified table11 := ⟨closure11,pairs_from_upper upper11_all,good11_all,bad11_all⟩
#print axioms table11Certified
end LovaszMin.ElevenPackedData
