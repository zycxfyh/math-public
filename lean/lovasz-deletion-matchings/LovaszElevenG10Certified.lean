import LovaszElevenPackedScalePilot
import LovaszElevenG10Block0
import LovaszElevenG10Block1
import LovaszElevenG10Block2
import LovaszElevenG10Block3
import LovaszElevenG10Block4
import LovaszElevenG10Block5
import LovaszElevenG10Block6
import LovaszElevenG10Block7
import LovaszElevenG10Block8
import LovaszElevenG10Block9
import LovaszElevenG10Block10
import LovaszElevenG10Block11
import LovaszElevenPackedHeavySingle
import LovaszElevenUpperHeavyPilot
import LovaszElevenG10Block12
import LovaszElevenG10Block13
import LovaszElevenG10Block14
import LovaszElevenG10Block15
import LovaszElevenG10Block16
import LovaszElevenG10Block17
import LovaszElevenG10Block18
import LovaszElevenG10Block19
import LovaszElevenG10Block20
import LovaszElevenG10Block21
import LovaszElevenG10Block22
import LovaszElevenG10Block23
import LovaszElevenG10Block24
import LovaszElevenFastHeavyPilot
namespace LovaszMin.ElevenPackedData
open ElevenPackedGroup ElevenPackedUpper ElevenPackedBlocks ElevenFastStats ElevenPartialClosure ElevenMasks ElevenFiniteSemantics
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem closure10 : Closed (groupEdges table10.s table10.p table10.c) table10.parts := by
  apply closed_from_rows (by decide +kernel)
  intro i hi
  change i<206 at hi
  by_cases h0:i<16
  · exact close_block_sound close10_0 i (by change 0 ≤ i ∧ i < 16;omega)
  by_cases h16:i<32
  · exact close_block_sound close10_16 i (by change 16 ≤ i ∧ i < 32;omega)
  by_cases h32:i<48
  · exact close_block_sound close10_32 i (by change 32 ≤ i ∧ i < 48;omega)
  by_cases h48:i<64
  · exact close_block_sound close10_48 i (by change 48 ≤ i ∧ i < 64;omega)
  by_cases h64:i<80
  · exact close_block_sound close10_64 i (by change 64 ≤ i ∧ i < 80;omega)
  by_cases h80:i<96
  · exact close_block_sound close10_80 i (by change 80 ≤ i ∧ i < 96;omega)
  by_cases h96:i<112
  · exact close_block_sound close10_96 i (by change 96 ≤ i ∧ i < 112;omega)
  by_cases h112:i<128
  · exact close_block_sound close10_112 i (by change 112 ≤ i ∧ i < 128;omega)
  by_cases h128:i<144
  · exact close_block_sound close10_128 i (by change 128 ≤ i ∧ i < 144;omega)
  by_cases h144:i<160
  · exact close_block_sound close10_144 i (by change 144 ≤ i ∧ i < 160;omega)
  by_cases h160:i<176
  · exact close_block_sound close10_160 i (by change 160 ≤ i ∧ i < 176;omega)
  by_cases h176:i<192
  · exact close_block_sound close10_176 i (by change 176 ≤ i ∧ i < 192;omega)
  exact close_block_sound close10_192 i (by change 192 ≤ i ∧ i < 206;omega)

theorem upper10_all : ∀ i<table10.parts.size,∀ j,i≤j→j<table10.parts.size→∃ k<table10.total,table10.lookup k=table10.parts[i]!|||table10.parts[j]! := by
  intro i hi j hij hj
  change i<206 at hi
  by_cases h0:i<1
  · exact pair_block_sound pair10_0 i (by change 0 ≤ i ∧ i < 1;omega) j hj
  by_cases h1:i<2
  · exact upperblock_sound upper10_1 i (by change 1 ≤ i ∧ i < 2;omega) j hij hj
  by_cases h2:i<10
  · exact upperblock_sound upper10_2 i (by change 2 ≤ i ∧ i < 10;omega) j hij hj
  by_cases h10:i<18
  · exact upperblock_sound upper10_10 i (by change 10 ≤ i ∧ i < 18;omega) j hij hj
  by_cases h18:i<26
  · exact upperblock_sound upper10_18 i (by change 18 ≤ i ∧ i < 26;omega) j hij hj
  by_cases h26:i<34
  · exact upperblock_sound upper10_26 i (by change 26 ≤ i ∧ i < 34;omega) j hij hj
  by_cases h34:i<42
  · exact upperblock_sound upper10_34 i (by change 34 ≤ i ∧ i < 42;omega) j hij hj
  by_cases h42:i<50
  · exact upperblock_sound upper10_42 i (by change 42 ≤ i ∧ i < 50;omega) j hij hj
  by_cases h50:i<58
  · exact upperblock_sound upper10_50 i (by change 50 ≤ i ∧ i < 58;omega) j hij hj
  by_cases h58:i<66
  · exact upperblock_sound upper10_58 i (by change 58 ≤ i ∧ i < 66;omega) j hij hj
  by_cases h66:i<74
  · exact upperblock_sound upper10_66 i (by change 66 ≤ i ∧ i < 74;omega) j hij hj
  by_cases h74:i<82
  · exact upperblock_sound upper10_74 i (by change 74 ≤ i ∧ i < 82;omega) j hij hj
  by_cases h82:i<90
  · exact upperblock_sound upper10_82 i (by change 82 ≤ i ∧ i < 90;omega) j hij hj
  by_cases h90:i<98
  · exact upperblock_sound upper10_90 i (by change 90 ≤ i ∧ i < 98;omega) j hij hj
  by_cases h98:i<106
  · exact upperblock_sound upper10_98 i (by change 98 ≤ i ∧ i < 106;omega) j hij hj
  by_cases h106:i<114
  · exact upperblock_sound upper10_106 i (by change 106 ≤ i ∧ i < 114;omega) j hij hj
  by_cases h114:i<122
  · exact upperblock_sound upper10_114 i (by change 114 ≤ i ∧ i < 122;omega) j hij hj
  by_cases h122:i<130
  · exact upperblock_sound upper10_122 i (by change 122 ≤ i ∧ i < 130;omega) j hij hj
  by_cases h130:i<138
  · exact upperblock_sound upper10_130 i (by change 130 ≤ i ∧ i < 138;omega) j hij hj
  by_cases h138:i<146
  · exact upperblock_sound upper10_138 i (by change 138 ≤ i ∧ i < 146;omega) j hij hj
  by_cases h146:i<154
  · exact upperblock_sound upper10_146 i (by change 146 ≤ i ∧ i < 154;omega) j hij hj
  by_cases h154:i<162
  · exact upperblock_sound upper10_154 i (by change 154 ≤ i ∧ i < 162;omega) j hij hj
  by_cases h162:i<170
  · exact upperblock_sound upper10_162 i (by change 162 ≤ i ∧ i < 170;omega) j hij hj
  by_cases h170:i<178
  · exact upperblock_sound upper10_170 i (by change 170 ≤ i ∧ i < 178;omega) j hij hj
  by_cases h178:i<186
  · exact upperblock_sound upper10_178 i (by change 178 ≤ i ∧ i < 186;omega) j hij hj
  by_cases h186:i<194
  · exact upperblock_sound upper10_186 i (by change 186 ≤ i ∧ i < 194;omega) j hij hj
  by_cases h194:i<202
  · exact upperblock_sound upper10_194 i (by change 194 ≤ i ∧ i < 202;omega) j hij hj
  exact upperblock_sound upper10_202 i (by change 202 ≤ i ∧ i < 206;omega) j hij hj

theorem good10_all : ∀ i<table10.good.size,groupLow table10.s table10.p table10.c (table10.entry i).mask=(table10.entry i).low ∧ groupCount table10.s table10.p table10.c (table10.entry i).mask=(table10.entry i).count := by
  intro i hi
  change i<5370 at hi
  by_cases h0:i<64
  · exact fastgood_sound good10_0 i (by omega)
  by_cases h64:i<320
  · exact fastgood_sound good10_64 i (by omega)
  by_cases h320:i<576
  · exact fastgood_sound good10_320 i (by omega)
  by_cases h576:i<832
  · exact fastgood_sound good10_576 i (by omega)
  by_cases h832:i<1088
  · exact fastgood_sound good10_832 i (by omega)
  by_cases h1088:i<1344
  · exact fastgood_sound good10_1088 i (by omega)
  by_cases h1344:i<1600
  · exact fastgood_sound good10_1344 i (by omega)
  by_cases h1600:i<1856
  · exact fastgood_sound good10_1600 i (by omega)
  by_cases h1856:i<2112
  · exact fastgood_sound good10_1856 i (by omega)
  by_cases h2112:i<2368
  · exact fastgood_sound good10_2112 i (by omega)
  by_cases h2368:i<2624
  · exact fastgood_sound good10_2368 i (by omega)
  by_cases h2624:i<2880
  · exact fastgood_sound good10_2624 i (by omega)
  by_cases h2880:i<3136
  · exact fastgood_sound good10_2880 i (by omega)
  by_cases h3136:i<3392
  · exact fastgood_sound good10_3136 i (by omega)
  by_cases h3392:i<3648
  · exact fastgood_sound good10_3392 i (by omega)
  by_cases h3648:i<3904
  · exact fastgood_sound good10_3648 i (by omega)
  by_cases h3904:i<4160
  · exact fastgood_sound good10_3904 i (by omega)
  by_cases h4160:i<4416
  · exact fastgood_sound good10_4160 i (by omega)
  by_cases h4416:i<4672
  · exact fastgood_sound good10_4416 i (by omega)
  by_cases h4672:i<4928
  · exact fastgood_sound good10_4672 i (by omega)
  by_cases h4928:i<5184
  · exact fastgood_sound good10_4928 i (by omega)
  exact fastgood_sound good10_5184 i (by omega)

theorem bad10_all : ∀ i<table10.bad.size,groupOK table10.s table10.p table10.c (table10.bad.get i)=false := by
  intro i hi
  change i<5126 at hi
  by_cases h0:i<64
  · exact fastbad_sound bad10_0 i (by omega)
  by_cases h64:i<320
  · exact fastbad_sound bad10_64 i (by omega)
  by_cases h320:i<576
  · exact fastbad_sound bad10_320 i (by omega)
  by_cases h576:i<832
  · exact fastbad_sound bad10_576 i (by omega)
  by_cases h832:i<1088
  · exact fastbad_sound bad10_832 i (by omega)
  by_cases h1088:i<1344
  · exact fastbad_sound bad10_1088 i (by omega)
  by_cases h1344:i<1600
  · exact fastbad_sound bad10_1344 i (by omega)
  by_cases h1600:i<1856
  · exact fastbad_sound bad10_1600 i (by omega)
  by_cases h1856:i<2112
  · exact fastbad_sound bad10_1856 i (by omega)
  by_cases h2112:i<2368
  · exact fastbad_sound bad10_2112 i (by omega)
  by_cases h2368:i<2624
  · exact fastbad_sound bad10_2368 i (by omega)
  by_cases h2624:i<2880
  · exact fastbad_sound bad10_2624 i (by omega)
  by_cases h2880:i<3136
  · exact fastbad_sound bad10_2880 i (by omega)
  by_cases h3136:i<3392
  · exact fastbad_sound bad10_3136 i (by omega)
  by_cases h3392:i<3648
  · exact fastbad_sound bad10_3392 i (by omega)
  by_cases h3648:i<3904
  · exact fastbad_sound bad10_3648 i (by omega)
  by_cases h3904:i<4160
  · exact fastbad_sound bad10_3904 i (by omega)
  by_cases h4160:i<4416
  · exact fastbad_sound bad10_4160 i (by omega)
  by_cases h4416:i<4672
  · exact fastbad_sound bad10_4416 i (by omega)
  by_cases h4672:i<4928
  · exact fastbad_sound bad10_4672 i (by omega)
  exact fastbad_sound bad10_4928 i (by omega)

theorem table10Certified : Certified table10 := ⟨closure10,pairs_from_upper upper10_all,good10_all,bad10_all⟩
#print axioms table10Certified
end LovaszMin.ElevenPackedData
