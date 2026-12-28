import KeyList
import Erdos934Cert.D6_N1_2_20_Base
/- UNCOMPILED. 91 exact stored missing-shift witnesses. -/
namespace Erdos934.AbelianSix.ProofData.D6_N1_2_20
def rows_5 : List (RejectRow3 40) := [⟨6,7,0,0,18⟩,⟨6,8,0,0,1⟩,⟨6,9,0,0,7⟩,⟨6,10,0,0,19⟩,⟨6,11,0,0,1⟩,⟨6,12,0,0,1⟩,⟨6,13,0,0,1⟩,⟨6,14,0,0,1⟩,⟨6,15,0,0,1⟩,⟨6,16,0,0,1⟩,⟨6,17,0,0,1⟩,⟨6,18,0,0,7⟩,⟨6,19,0,0,7⟩,⟨7,8,0,0,1⟩,⟨7,9,0,0,6⟩,⟨7,10,0,0,1⟩,⟨7,11,0,0,18⟩,⟨7,12,0,0,1⟩,⟨7,13,0,0,1⟩,⟨7,14,0,0,1⟩,⟨7,15,0,0,1⟩,⟨7,16,0,0,1⟩,⟨7,17,0,0,1⟩,⟨7,18,0,0,6⟩,⟨7,19,0,0,6⟩,⟨8,9,0,0,2⟩,⟨8,10,0,0,1⟩,⟨8,11,0,0,1⟩,⟨8,12,0,0,2⟩,⟨8,13,0,0,1⟩,⟨8,14,0,0,1⟩,⟨8,15,0,0,1⟩,⟨8,16,0,0,1⟩,⟨8,17,0,0,1⟩,⟨8,18,0,0,2⟩,⟨8,19,0,0,2⟩,⟨9,10,0,0,11⟩,⟨9,11,0,0,10⟩,⟨9,12,0,0,2⟩,⟨9,13,0,0,2⟩,⟨9,14,0,0,3⟩,⟨9,15,0,0,2⟩,⟨9,16,0,0,2⟩,⟨9,17,0,0,2⟩,⟨9,18,0,0,2⟩,⟨9,19,0,0,2⟩,⟨10,11,0,0,9⟩,⟨10,12,0,0,1⟩,⟨10,13,0,0,1⟩,⟨10,14,0,0,3⟩,⟨10,15,0,0,1⟩,⟨10,16,0,0,1⟩,⟨10,17,0,0,1⟩,⟨10,18,0,0,3⟩,⟨10,19,0,0,3⟩,⟨11,12,0,0,1⟩,⟨11,13,0,0,1⟩,⟨11,14,0,0,1⟩,⟨11,15,0,0,2⟩,⟨11,16,0,0,1⟩,⟨11,17,0,0,1⟩,⟨11,18,0,0,2⟩,⟨11,19,0,0,2⟩,⟨12,13,0,0,2⟩,⟨12,14,0,0,1⟩,⟨12,15,0,0,1⟩,⟨12,16,0,0,2⟩,⟨12,17,0,0,1⟩,⟨12,18,0,0,2⟩,⟨12,19,0,0,3⟩,⟨13,14,0,0,1⟩,⟨13,15,0,0,1⟩,⟨13,16,0,0,1⟩,⟨13,17,0,0,2⟩,⟨13,18,0,0,3⟩,⟨13,19,0,0,2⟩,⟨14,15,0,0,2⟩,⟨14,16,0,0,1⟩,⟨14,17,0,0,1⟩,⟨14,18,0,0,2⟩,⟨14,19,0,0,2⟩,⟨15,16,0,0,1⟩,⟨15,17,0,0,1⟩,⟨15,18,0,0,2⟩,⟨15,19,0,0,2⟩,⟨16,17,0,0,2⟩,⟨16,18,0,0,12⟩,⟨16,19,0,0,12⟩,⟨17,18,0,0,11⟩,⟨17,19,0,0,10⟩,⟨18,19,0,0,2⟩]
private def rows_5_chunk_0 : List (RejectRow3 40) := [⟨6,7,0,0,18⟩,⟨6,8,0,0,1⟩,⟨6,9,0,0,7⟩,⟨6,10,0,0,19⟩,⟨6,11,0,0,1⟩,⟨6,12,0,0,1⟩,⟨6,13,0,0,1⟩,⟨6,14,0,0,1⟩,⟨6,15,0,0,1⟩,⟨6,16,0,0,1⟩,⟨6,17,0,0,1⟩,⟨6,18,0,0,7⟩,⟨6,19,0,0,7⟩,⟨7,8,0,0,1⟩,⟨7,9,0,0,6⟩,⟨7,10,0,0,1⟩,⟨7,11,0,0,18⟩,⟨7,12,0,0,1⟩,⟨7,13,0,0,1⟩,⟨7,14,0,0,1⟩,⟨7,15,0,0,1⟩,⟨7,16,0,0,1⟩,⟨7,17,0,0,1⟩,⟨7,18,0,0,6⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem all_5_fast_0 : rows_5_chunk_0.all (fastRow3 decode 5) = true := by rfl
private def rows_5_chunk_1 : List (RejectRow3 40) := [⟨7,19,0,0,6⟩,⟨8,9,0,0,2⟩,⟨8,10,0,0,1⟩,⟨8,11,0,0,1⟩,⟨8,12,0,0,2⟩,⟨8,13,0,0,1⟩,⟨8,14,0,0,1⟩,⟨8,15,0,0,1⟩,⟨8,16,0,0,1⟩,⟨8,17,0,0,1⟩,⟨8,18,0,0,2⟩,⟨8,19,0,0,2⟩,⟨9,10,0,0,11⟩,⟨9,11,0,0,10⟩,⟨9,12,0,0,2⟩,⟨9,13,0,0,2⟩,⟨9,14,0,0,3⟩,⟨9,15,0,0,2⟩,⟨9,16,0,0,2⟩,⟨9,17,0,0,2⟩,⟨9,18,0,0,2⟩,⟨9,19,0,0,2⟩,⟨10,11,0,0,9⟩,⟨10,12,0,0,1⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem all_5_fast_1 : rows_5_chunk_1.all (fastRow3 decode 5) = true := by rfl
private def rows_5_chunk_2 : List (RejectRow3 40) := [⟨10,13,0,0,1⟩,⟨10,14,0,0,3⟩,⟨10,15,0,0,1⟩,⟨10,16,0,0,1⟩,⟨10,17,0,0,1⟩,⟨10,18,0,0,3⟩,⟨10,19,0,0,3⟩,⟨11,12,0,0,1⟩,⟨11,13,0,0,1⟩,⟨11,14,0,0,1⟩,⟨11,15,0,0,2⟩,⟨11,16,0,0,1⟩,⟨11,17,0,0,1⟩,⟨11,18,0,0,2⟩,⟨11,19,0,0,2⟩,⟨12,13,0,0,2⟩,⟨12,14,0,0,1⟩,⟨12,15,0,0,1⟩,⟨12,16,0,0,2⟩,⟨12,17,0,0,1⟩,⟨12,18,0,0,2⟩,⟨12,19,0,0,3⟩,⟨13,14,0,0,1⟩,⟨13,15,0,0,1⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem all_5_fast_2 : rows_5_chunk_2.all (fastRow3 decode 5) = true := by rfl
private def rows_5_chunk_3 : List (RejectRow3 40) := [⟨13,16,0,0,1⟩,⟨13,17,0,0,2⟩,⟨13,18,0,0,3⟩,⟨13,19,0,0,2⟩,⟨14,15,0,0,2⟩,⟨14,16,0,0,1⟩,⟨14,17,0,0,1⟩,⟨14,18,0,0,2⟩,⟨14,19,0,0,2⟩,⟨15,16,0,0,1⟩,⟨15,17,0,0,1⟩,⟨15,18,0,0,2⟩,⟨15,19,0,0,2⟩,⟨16,17,0,0,2⟩,⟨16,18,0,0,12⟩,⟨16,19,0,0,12⟩,⟨17,18,0,0,11⟩,⟨17,19,0,0,10⟩,⟨18,19,0,0,2⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem all_5_fast_3 : rows_5_chunk_3.all (fastRow3 decode 5) = true := by rfl
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem all_5 : rows_5.all (checkRow3 decode 5) = true := by
  apply fastRows3_sound
  change (rows_5_chunk_0 ++ rows_5_chunk_1 ++ rows_5_chunk_2 ++ rows_5_chunk_3).all (fastRow3 decode 5) = true
  simp only [List.all_append, all_5_fast_0, all_5_fast_1, all_5_fast_2, all_5_fast_3, Bool.true_and, Bool.and_true]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem keys_5 : rowKeys3 rows_5 = expected3 decode key W 5 :=
  keysFromList3_sound decode key W 5 rows_5 (by rfl)
theorem rejected_5 : ∀ b c : Fin 40, Norm3 decode key 5 b c → (5,b,c) ∉ W → ¬ Covers (SignedK (decode ∘ tuple3 5 b c)) :=
  checkedShard3 decode key W 5 rows_5 all_5 keys_5
end Erdos934.AbelianSix.ProofData.D6_N1_2_20

/- UNCOMPILED. 78 exact stored missing-shift witnesses. -/
namespace Erdos934.AbelianSix.ProofData.D6_N1_2_20
def rows_6 : List (RejectRow3 40) := [⟨7,8,0,0,11⟩,⟨7,9,0,0,11⟩,⟨7,10,0,0,8⟩,⟨7,11,0,0,8⟩,⟨7,12,0,0,2⟩,⟨7,13,0,0,2⟩,⟨7,14,0,0,4⟩,⟨7,15,0,0,4⟩,⟨7,16,0,0,3⟩,⟨7,17,0,0,3⟩,⟨7,18,0,0,3⟩,⟨7,19,0,0,3⟩,⟨8,9,0,0,13⟩,⟨8,10,0,0,1⟩,⟨8,11,0,0,1⟩,⟨8,12,0,0,1⟩,⟨8,13,0,0,9⟩,⟨8,14,0,0,1⟩,⟨8,15,0,0,5⟩,⟨8,16,0,0,1⟩,⟨8,17,0,0,1⟩,⟨8,18,0,0,1⟩,⟨8,19,0,0,1⟩,⟨9,10,0,0,1⟩,⟨9,11,0,0,1⟩,⟨9,12,0,0,1⟩,⟨9,13,0,0,8⟩,⟨9,14,0,0,4⟩,⟨9,15,0,0,1⟩,⟨9,16,0,0,1⟩,⟨9,17,0,0,1⟩,⟨9,18,0,0,1⟩,⟨9,19,0,0,1⟩,⟨10,11,0,0,8⟩,⟨10,12,0,0,1⟩,⟨10,13,0,0,8⟩,⟨10,14,0,0,1⟩,⟨10,15,0,0,1⟩,⟨10,16,0,0,1⟩,⟨10,17,0,0,3⟩,⟨10,18,0,0,1⟩,⟨10,19,0,0,1⟩,⟨11,12,0,0,1⟩,⟨11,13,0,0,9⟩,⟨11,14,0,0,1⟩,⟨11,15,0,0,1⟩,⟨11,16,1,1,2⟩,⟨11,17,0,0,1⟩,⟨11,18,0,0,1⟩,⟨11,19,0,0,1⟩,⟨12,13,0,0,2⟩,⟨12,14,0,0,1⟩,⟨12,15,0,0,1⟩,⟨12,16,0,0,1⟩,⟨12,17,0,0,1⟩,⟨12,18,0,0,1⟩,⟨12,19,0,0,3⟩,⟨13,14,0,0,4⟩,⟨13,15,0,0,5⟩,⟨13,16,0,0,9⟩,⟨13,17,0,0,3⟩,⟨13,18,0,0,3⟩,⟨13,19,0,0,3⟩,⟨14,15,0,0,4⟩,⟨14,16,0,0,1⟩,⟨14,17,0,0,1⟩,⟨14,18,0,0,1⟩,⟨14,19,0,0,1⟩,⟨15,16,0,0,1⟩,⟨15,17,0,0,1⟩,⟨15,18,0,0,1⟩,⟨15,19,0,0,1⟩,⟨16,17,0,0,20⟩,⟨16,18,0,0,1⟩,⟨16,19,0,0,15⟩,⟨17,18,0,0,15⟩,⟨17,19,0,0,1⟩,⟨18,19,0,0,8⟩]
private def rows_6_chunk_0 : List (RejectRow3 40) := [⟨7,8,0,0,11⟩,⟨7,9,0,0,11⟩,⟨7,10,0,0,8⟩,⟨7,11,0,0,8⟩,⟨7,12,0,0,2⟩,⟨7,13,0,0,2⟩,⟨7,14,0,0,4⟩,⟨7,15,0,0,4⟩,⟨7,16,0,0,3⟩,⟨7,17,0,0,3⟩,⟨7,18,0,0,3⟩,⟨7,19,0,0,3⟩,⟨8,9,0,0,13⟩,⟨8,10,0,0,1⟩,⟨8,11,0,0,1⟩,⟨8,12,0,0,1⟩,⟨8,13,0,0,9⟩,⟨8,14,0,0,1⟩,⟨8,15,0,0,5⟩,⟨8,16,0,0,1⟩,⟨8,17,0,0,1⟩,⟨8,18,0,0,1⟩,⟨8,19,0,0,1⟩,⟨9,10,0,0,1⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem all_6_fast_0 : rows_6_chunk_0.all (fastRow3 decode 6) = true := by rfl
private def rows_6_chunk_1 : List (RejectRow3 40) := [⟨9,11,0,0,1⟩,⟨9,12,0,0,1⟩,⟨9,13,0,0,8⟩,⟨9,14,0,0,4⟩,⟨9,15,0,0,1⟩,⟨9,16,0,0,1⟩,⟨9,17,0,0,1⟩,⟨9,18,0,0,1⟩,⟨9,19,0,0,1⟩,⟨10,11,0,0,8⟩,⟨10,12,0,0,1⟩,⟨10,13,0,0,8⟩,⟨10,14,0,0,1⟩,⟨10,15,0,0,1⟩,⟨10,16,0,0,1⟩,⟨10,17,0,0,3⟩,⟨10,18,0,0,1⟩,⟨10,19,0,0,1⟩,⟨11,12,0,0,1⟩,⟨11,13,0,0,9⟩,⟨11,14,0,0,1⟩,⟨11,15,0,0,1⟩,⟨11,16,1,1,2⟩,⟨11,17,0,0,1⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem all_6_fast_1 : rows_6_chunk_1.all (fastRow3 decode 6) = true := by rfl
private def rows_6_chunk_2 : List (RejectRow3 40) := [⟨11,18,0,0,1⟩,⟨11,19,0,0,1⟩,⟨12,13,0,0,2⟩,⟨12,14,0,0,1⟩,⟨12,15,0,0,1⟩,⟨12,16,0,0,1⟩,⟨12,17,0,0,1⟩,⟨12,18,0,0,1⟩,⟨12,19,0,0,3⟩,⟨13,14,0,0,4⟩,⟨13,15,0,0,5⟩,⟨13,16,0,0,9⟩,⟨13,17,0,0,3⟩,⟨13,18,0,0,3⟩,⟨13,19,0,0,3⟩,⟨14,15,0,0,4⟩,⟨14,16,0,0,1⟩,⟨14,17,0,0,1⟩,⟨14,18,0,0,1⟩,⟨14,19,0,0,1⟩,⟨15,16,0,0,1⟩,⟨15,17,0,0,1⟩,⟨15,18,0,0,1⟩,⟨15,19,0,0,1⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem all_6_fast_2 : rows_6_chunk_2.all (fastRow3 decode 6) = true := by rfl
private def rows_6_chunk_3 : List (RejectRow3 40) := [⟨16,17,0,0,20⟩,⟨16,18,0,0,1⟩,⟨16,19,0,0,15⟩,⟨17,18,0,0,15⟩,⟨17,19,0,0,1⟩,⟨18,19,0,0,8⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem all_6_fast_3 : rows_6_chunk_3.all (fastRow3 decode 6) = true := by rfl
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem all_6 : rows_6.all (checkRow3 decode 6) = true := by
  apply fastRows3_sound
  change (rows_6_chunk_0 ++ rows_6_chunk_1 ++ rows_6_chunk_2 ++ rows_6_chunk_3).all (fastRow3 decode 6) = true
  simp only [List.all_append, all_6_fast_0, all_6_fast_1, all_6_fast_2, all_6_fast_3, Bool.true_and, Bool.and_true]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem keys_6 : rowKeys3 rows_6 = expected3 decode key W 6 :=
  keysFromList3_sound decode key W 6 rows_6 (by rfl)
theorem rejected_6 : ∀ b c : Fin 40, Norm3 decode key 6 b c → (6,b,c) ∉ W → ¬ Covers (SignedK (decode ∘ tuple3 6 b c)) :=
  checkedShard3 decode key W 6 rows_6 all_6 keys_6
end Erdos934.AbelianSix.ProofData.D6_N1_2_20

/- UNCOMPILED. 66 exact stored missing-shift witnesses. -/
namespace Erdos934.AbelianSix.ProofData.D6_N1_2_20
def rows_7 : List (RejectRow3 40) := [⟨8,9,0,0,13⟩,⟨8,10,0,0,1⟩,⟨8,11,0,0,1⟩,⟨8,12,0,0,1⟩,⟨8,13,0,0,9⟩,⟨8,14,0,0,5⟩,⟨8,15,0,0,1⟩,⟨8,16,0,0,1⟩,⟨8,17,0,0,1⟩,⟨8,18,0,0,1⟩,⟨8,19,0,0,1⟩,⟨9,10,0,0,1⟩,⟨9,11,0,0,1⟩,⟨9,12,0,0,1⟩,⟨9,13,0,0,8⟩,⟨9,14,0,0,1⟩,⟨9,15,0,0,4⟩,⟨9,16,0,0,1⟩,⟨9,17,0,0,1⟩,⟨9,18,0,0,1⟩,⟨9,19,0,0,1⟩,⟨10,11,0,0,8⟩,⟨10,12,0,0,1⟩,⟨10,13,0,0,9⟩,⟨10,14,0,0,1⟩,⟨10,15,0,0,1⟩,⟨10,16,1,1,3⟩,⟨10,17,0,0,1⟩,⟨10,18,0,0,1⟩,⟨10,19,0,0,1⟩,⟨11,12,0,0,1⟩,⟨11,13,0,0,8⟩,⟨11,14,0,0,1⟩,⟨11,15,0,0,1⟩,⟨11,16,0,0,1⟩,⟨11,17,0,0,2⟩,⟨11,18,0,0,1⟩,⟨11,19,0,0,1⟩,⟨12,13,0,0,2⟩,⟨12,14,0,0,1⟩,⟨12,15,0,0,1⟩,⟨12,16,0,0,1⟩,⟨12,17,0,0,1⟩,⟨12,18,0,0,2⟩,⟨12,19,0,0,1⟩,⟨13,14,0,0,5⟩,⟨13,15,0,0,4⟩,⟨13,16,0,0,9⟩,⟨13,17,0,0,2⟩,⟨13,18,0,0,2⟩,⟨13,19,0,0,2⟩,⟨14,15,0,0,4⟩,⟨14,16,0,0,1⟩,⟨14,17,0,0,1⟩,⟨14,18,0,0,1⟩,⟨14,19,0,0,1⟩,⟨15,16,0,0,1⟩,⟨15,17,0,0,1⟩,⟨15,18,0,0,1⟩,⟨15,19,0,0,1⟩,⟨16,17,0,0,20⟩,⟨16,18,0,0,14⟩,⟨16,19,0,0,1⟩,⟨17,18,0,0,1⟩,⟨17,19,0,0,14⟩,⟨18,19,0,0,8⟩]
private def rows_7_chunk_0 : List (RejectRow3 40) := [⟨8,9,0,0,13⟩,⟨8,10,0,0,1⟩,⟨8,11,0,0,1⟩,⟨8,12,0,0,1⟩,⟨8,13,0,0,9⟩,⟨8,14,0,0,5⟩,⟨8,15,0,0,1⟩,⟨8,16,0,0,1⟩,⟨8,17,0,0,1⟩,⟨8,18,0,0,1⟩,⟨8,19,0,0,1⟩,⟨9,10,0,0,1⟩,⟨9,11,0,0,1⟩,⟨9,12,0,0,1⟩,⟨9,13,0,0,8⟩,⟨9,14,0,0,1⟩,⟨9,15,0,0,4⟩,⟨9,16,0,0,1⟩,⟨9,17,0,0,1⟩,⟨9,18,0,0,1⟩,⟨9,19,0,0,1⟩,⟨10,11,0,0,8⟩,⟨10,12,0,0,1⟩,⟨10,13,0,0,9⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem all_7_fast_0 : rows_7_chunk_0.all (fastRow3 decode 7) = true := by rfl
private def rows_7_chunk_1 : List (RejectRow3 40) := [⟨10,14,0,0,1⟩,⟨10,15,0,0,1⟩,⟨10,16,1,1,3⟩,⟨10,17,0,0,1⟩,⟨10,18,0,0,1⟩,⟨10,19,0,0,1⟩,⟨11,12,0,0,1⟩,⟨11,13,0,0,8⟩,⟨11,14,0,0,1⟩,⟨11,15,0,0,1⟩,⟨11,16,0,0,1⟩,⟨11,17,0,0,2⟩,⟨11,18,0,0,1⟩,⟨11,19,0,0,1⟩,⟨12,13,0,0,2⟩,⟨12,14,0,0,1⟩,⟨12,15,0,0,1⟩,⟨12,16,0,0,1⟩,⟨12,17,0,0,1⟩,⟨12,18,0,0,2⟩,⟨12,19,0,0,1⟩,⟨13,14,0,0,5⟩,⟨13,15,0,0,4⟩,⟨13,16,0,0,9⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem all_7_fast_1 : rows_7_chunk_1.all (fastRow3 decode 7) = true := by rfl
private def rows_7_chunk_2 : List (RejectRow3 40) := [⟨13,17,0,0,2⟩,⟨13,18,0,0,2⟩,⟨13,19,0,0,2⟩,⟨14,15,0,0,4⟩,⟨14,16,0,0,1⟩,⟨14,17,0,0,1⟩,⟨14,18,0,0,1⟩,⟨14,19,0,0,1⟩,⟨15,16,0,0,1⟩,⟨15,17,0,0,1⟩,⟨15,18,0,0,1⟩,⟨15,19,0,0,1⟩,⟨16,17,0,0,20⟩,⟨16,18,0,0,14⟩,⟨16,19,0,0,1⟩,⟨17,18,0,0,1⟩,⟨17,19,0,0,14⟩,⟨18,19,0,0,8⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem all_7_fast_2 : rows_7_chunk_2.all (fastRow3 decode 7) = true := by rfl
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem all_7 : rows_7.all (checkRow3 decode 7) = true := by
  apply fastRows3_sound
  change (rows_7_chunk_0 ++ rows_7_chunk_1 ++ rows_7_chunk_2).all (fastRow3 decode 7) = true
  simp only [List.all_append, all_7_fast_0, all_7_fast_1, all_7_fast_2, Bool.true_and, Bool.and_true]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem keys_7 : rowKeys3 rows_7 = expected3 decode key W 7 :=
  keysFromList3_sound decode key W 7 rows_7 (by rfl)
theorem rejected_7 : ∀ b c : Fin 40, Norm3 decode key 7 b c → (7,b,c) ∉ W → ¬ Covers (SignedK (decode ∘ tuple3 7 b c)) :=
  checkedShard3 decode key W 7 rows_7 all_7 keys_7
end Erdos934.AbelianSix.ProofData.D6_N1_2_20

/- UNCOMPILED. 55 exact stored missing-shift witnesses. -/
namespace Erdos934.AbelianSix.ProofData.D6_N1_2_20
def rows_8 : List (RejectRow3 40) := [⟨9,10,0,0,4⟩,⟨9,11,0,0,4⟩,⟨9,12,0,0,2⟩,⟨9,13,0,0,2⟩,⟨9,14,0,0,5⟩,⟨9,15,0,0,5⟩,⟨9,16,0,0,2⟩,⟨9,17,0,0,2⟩,⟨9,18,0,0,5⟩,⟨9,19,0,0,5⟩,⟨10,11,0,0,4⟩,⟨10,12,0,0,1⟩,⟨10,13,0,0,1⟩,⟨10,14,0,0,1⟩,⟨10,15,0,0,1⟩,⟨10,16,0,0,1⟩,⟨10,17,0,0,4⟩,⟨10,18,0,0,1⟩,⟨10,19,1,1,7⟩,⟨11,12,0,0,1⟩,⟨11,13,0,0,1⟩,⟨11,14,0,0,1⟩,⟨11,15,0,0,1⟩,⟨11,16,0,0,1⟩,⟨11,17,0,0,4⟩,⟨11,18,1,1,6⟩,⟨11,19,0,0,1⟩,⟨12,13,0,0,2⟩,⟨12,14,0,0,1⟩,⟨12,15,0,0,1⟩,⟨12,16,0,0,1⟩,⟨12,17,0,0,2⟩,⟨12,18,0,0,1⟩,⟨12,19,0,0,1⟩,⟨13,14,0,0,1⟩,⟨13,15,0,0,1⟩,⟨13,16,0,0,1⟩,⟨13,17,0,0,2⟩,⟨13,18,0,0,1⟩,⟨13,19,0,0,1⟩,⟨14,15,0,0,17⟩,⟨14,16,0,0,1⟩,⟨14,17,0,0,5⟩,⟨14,18,0,0,1⟩,⟨14,19,0,0,21⟩,⟨15,16,0,0,1⟩,⟨15,17,0,0,5⟩,⟨15,18,0,0,21⟩,⟨15,19,0,0,1⟩,⟨16,17,0,0,2⟩,⟨16,18,0,0,1⟩,⟨16,19,0,0,1⟩,⟨17,18,0,0,5⟩,⟨17,19,0,0,5⟩,⟨18,19,0,0,17⟩]
private def rows_8_chunk_0 : List (RejectRow3 40) := [⟨9,10,0,0,4⟩,⟨9,11,0,0,4⟩,⟨9,12,0,0,2⟩,⟨9,13,0,0,2⟩,⟨9,14,0,0,5⟩,⟨9,15,0,0,5⟩,⟨9,16,0,0,2⟩,⟨9,17,0,0,2⟩,⟨9,18,0,0,5⟩,⟨9,19,0,0,5⟩,⟨10,11,0,0,4⟩,⟨10,12,0,0,1⟩,⟨10,13,0,0,1⟩,⟨10,14,0,0,1⟩,⟨10,15,0,0,1⟩,⟨10,16,0,0,1⟩,⟨10,17,0,0,4⟩,⟨10,18,0,0,1⟩,⟨10,19,1,1,7⟩,⟨11,12,0,0,1⟩,⟨11,13,0,0,1⟩,⟨11,14,0,0,1⟩,⟨11,15,0,0,1⟩,⟨11,16,0,0,1⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem all_8_fast_0 : rows_8_chunk_0.all (fastRow3 decode 8) = true := by rfl
private def rows_8_chunk_1 : List (RejectRow3 40) := [⟨11,17,0,0,4⟩,⟨11,18,1,1,6⟩,⟨11,19,0,0,1⟩,⟨12,13,0,0,2⟩,⟨12,14,0,0,1⟩,⟨12,15,0,0,1⟩,⟨12,16,0,0,1⟩,⟨12,17,0,0,2⟩,⟨12,18,0,0,1⟩,⟨12,19,0,0,1⟩,⟨13,14,0,0,1⟩,⟨13,15,0,0,1⟩,⟨13,16,0,0,1⟩,⟨13,17,0,0,2⟩,⟨13,18,0,0,1⟩,⟨13,19,0,0,1⟩,⟨14,15,0,0,17⟩,⟨14,16,0,0,1⟩,⟨14,17,0,0,5⟩,⟨14,18,0,0,1⟩,⟨14,19,0,0,21⟩,⟨15,16,0,0,1⟩,⟨15,17,0,0,5⟩,⟨15,18,0,0,21⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem all_8_fast_1 : rows_8_chunk_1.all (fastRow3 decode 8) = true := by rfl
private def rows_8_chunk_2 : List (RejectRow3 40) := [⟨15,19,0,0,1⟩,⟨16,17,0,0,2⟩,⟨16,18,0,0,1⟩,⟨16,19,0,0,1⟩,⟨17,18,0,0,5⟩,⟨17,19,0,0,5⟩,⟨18,19,0,0,17⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem all_8_fast_2 : rows_8_chunk_2.all (fastRow3 decode 8) = true := by rfl
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem all_8 : rows_8.all (checkRow3 decode 8) = true := by
  apply fastRows3_sound
  change (rows_8_chunk_0 ++ rows_8_chunk_1 ++ rows_8_chunk_2).all (fastRow3 decode 8) = true
  simp only [List.all_append, all_8_fast_0, all_8_fast_1, all_8_fast_2, Bool.true_and, Bool.and_true]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem keys_8 : rowKeys3 rows_8 = expected3 decode key W 8 :=
  keysFromList3_sound decode key W 8 rows_8 (by rfl)
theorem rejected_8 : ∀ b c : Fin 40, Norm3 decode key 8 b c → (8,b,c) ∉ W → ¬ Covers (SignedK (decode ∘ tuple3 8 b c)) :=
  checkedShard3 decode key W 8 rows_8 all_8 keys_8
end Erdos934.AbelianSix.ProofData.D6_N1_2_20

/- UNCOMPILED. 45 exact stored missing-shift witnesses. -/
namespace Erdos934.AbelianSix.ProofData.D6_N1_2_20
def rows_9 : List (RejectRow3 40) := [⟨10,11,0,0,4⟩,⟨10,12,0,0,1⟩,⟨10,13,0,0,1⟩,⟨10,14,0,0,1⟩,⟨10,15,0,0,1⟩,⟨10,16,0,0,2⟩,⟨10,17,0,0,4⟩,⟨10,18,0,0,7⟩,⟨10,19,0,0,1⟩,⟨11,12,0,0,1⟩,⟨11,13,0,0,1⟩,⟨11,14,0,0,1⟩,⟨11,15,0,0,1⟩,⟨11,16,0,0,3⟩,⟨11,17,0,0,4⟩,⟨11,18,0,0,1⟩,⟨11,19,0,0,6⟩,⟨12,13,0,0,2⟩,⟨12,14,0,0,1⟩,⟨12,15,0,0,1⟩,⟨12,16,0,0,2⟩,⟨12,17,0,0,2⟩,⟨12,18,0,0,1⟩,⟨12,19,0,0,1⟩,⟨13,14,0,0,1⟩,⟨13,15,0,0,1⟩,⟨13,16,0,0,2⟩,⟨13,17,0,0,2⟩,⟨13,18,0,0,1⟩,⟨13,19,0,0,1⟩,⟨14,15,1,1,11⟩,⟨14,16,0,0,4⟩,⟨14,17,0,0,4⟩,⟨14,18,0,0,3⟩,⟨14,19,0,0,1⟩,⟨15,16,0,0,4⟩,⟨15,17,0,0,4⟩,⟨15,18,0,0,1⟩,⟨15,19,0,0,2⟩,⟨16,17,0,0,2⟩,⟨16,18,0,0,10⟩,⟨16,19,0,0,11⟩,⟨17,18,0,0,12⟩,⟨17,19,0,0,12⟩,⟨18,19,0,0,20⟩]
private def rows_9_chunk_0 : List (RejectRow3 40) := [⟨10,11,0,0,4⟩,⟨10,12,0,0,1⟩,⟨10,13,0,0,1⟩,⟨10,14,0,0,1⟩,⟨10,15,0,0,1⟩,⟨10,16,0,0,2⟩,⟨10,17,0,0,4⟩,⟨10,18,0,0,7⟩,⟨10,19,0,0,1⟩,⟨11,12,0,0,1⟩,⟨11,13,0,0,1⟩,⟨11,14,0,0,1⟩,⟨11,15,0,0,1⟩,⟨11,16,0,0,3⟩,⟨11,17,0,0,4⟩,⟨11,18,0,0,1⟩,⟨11,19,0,0,6⟩,⟨12,13,0,0,2⟩,⟨12,14,0,0,1⟩,⟨12,15,0,0,1⟩,⟨12,16,0,0,2⟩,⟨12,17,0,0,2⟩,⟨12,18,0,0,1⟩,⟨12,19,0,0,1⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem all_9_fast_0 : rows_9_chunk_0.all (fastRow3 decode 9) = true := by rfl
private def rows_9_chunk_1 : List (RejectRow3 40) := [⟨13,14,0,0,1⟩,⟨13,15,0,0,1⟩,⟨13,16,0,0,2⟩,⟨13,17,0,0,2⟩,⟨13,18,0,0,1⟩,⟨13,19,0,0,1⟩,⟨14,15,1,1,11⟩,⟨14,16,0,0,4⟩,⟨14,17,0,0,4⟩,⟨14,18,0,0,3⟩,⟨14,19,0,0,1⟩,⟨15,16,0,0,4⟩,⟨15,17,0,0,4⟩,⟨15,18,0,0,1⟩,⟨15,19,0,0,2⟩,⟨16,17,0,0,2⟩,⟨16,18,0,0,10⟩,⟨16,19,0,0,11⟩,⟨17,18,0,0,12⟩,⟨17,19,0,0,12⟩,⟨18,19,0,0,20⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem all_9_fast_1 : rows_9_chunk_1.all (fastRow3 decode 9) = true := by rfl
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem all_9 : rows_9.all (checkRow3 decode 9) = true := by
  apply fastRows3_sound
  change (rows_9_chunk_0 ++ rows_9_chunk_1).all (fastRow3 decode 9) = true
  simp only [List.all_append, all_9_fast_0, all_9_fast_1, Bool.true_and, Bool.and_true]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem keys_9 : rowKeys3 rows_9 = expected3 decode key W 9 :=
  keysFromList3_sound decode key W 9 rows_9 (by rfl)
theorem rejected_9 : ∀ b c : Fin 40, Norm3 decode key 9 b c → (9,b,c) ∉ W → ¬ Covers (SignedK (decode ∘ tuple3 9 b c)) :=
  checkedShard3 decode key W 9 rows_9 all_9 keys_9
end Erdos934.AbelianSix.ProofData.D6_N1_2_20

/- UNCOMPILED. 36 exact stored missing-shift witnesses. -/
namespace Erdos934.AbelianSix.ProofData.D6_N1_2_20
def rows_10 : List (RejectRow3 40) := [⟨11,12,0,0,4⟩,⟨11,13,0,0,4⟩,⟨11,14,0,0,3⟩,⟨11,15,0,0,3⟩,⟨11,16,0,0,3⟩,⟨11,17,0,0,3⟩,⟨11,18,0,0,5⟩,⟨11,19,0,0,5⟩,⟨12,13,0,0,4⟩,⟨12,14,0,0,1⟩,⟨12,15,0,0,1⟩,⟨12,16,0,0,1⟩,⟨12,17,0,0,1⟩,⟨12,18,0,0,1⟩,⟨12,19,0,0,15⟩,⟨13,14,0,0,1⟩,⟨13,15,0,0,1⟩,⟨13,16,0,0,1⟩,⟨13,17,0,0,1⟩,⟨13,18,0,0,15⟩,⟨13,19,0,0,1⟩,⟨14,15,0,0,8⟩,⟨14,16,0,0,1⟩,⟨14,17,0,0,19⟩,⟨14,18,0,0,1⟩,⟨14,19,0,0,1⟩,⟨15,16,0,0,19⟩,⟨15,17,0,0,1⟩,⟨15,18,0,0,1⟩,⟨15,19,0,0,1⟩,⟨16,17,0,0,12⟩,⟨16,18,0,0,1⟩,⟨16,19,0,0,1⟩,⟨17,18,0,0,1⟩,⟨17,19,0,0,1⟩,⟨18,19,0,0,16⟩]
private def rows_10_chunk_0 : List (RejectRow3 40) := [⟨11,12,0,0,4⟩,⟨11,13,0,0,4⟩,⟨11,14,0,0,3⟩,⟨11,15,0,0,3⟩,⟨11,16,0,0,3⟩,⟨11,17,0,0,3⟩,⟨11,18,0,0,5⟩,⟨11,19,0,0,5⟩,⟨12,13,0,0,4⟩,⟨12,14,0,0,1⟩,⟨12,15,0,0,1⟩,⟨12,16,0,0,1⟩,⟨12,17,0,0,1⟩,⟨12,18,0,0,1⟩,⟨12,19,0,0,15⟩,⟨13,14,0,0,1⟩,⟨13,15,0,0,1⟩,⟨13,16,0,0,1⟩,⟨13,17,0,0,1⟩,⟨13,18,0,0,15⟩,⟨13,19,0,0,1⟩,⟨14,15,0,0,8⟩,⟨14,16,0,0,1⟩,⟨14,17,0,0,19⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem all_10_fast_0 : rows_10_chunk_0.all (fastRow3 decode 10) = true := by rfl
private def rows_10_chunk_1 : List (RejectRow3 40) := [⟨14,18,0,0,1⟩,⟨14,19,0,0,1⟩,⟨15,16,0,0,19⟩,⟨15,17,0,0,1⟩,⟨15,18,0,0,1⟩,⟨15,19,0,0,1⟩,⟨16,17,0,0,12⟩,⟨16,18,0,0,1⟩,⟨16,19,0,0,1⟩,⟨17,18,0,0,1⟩,⟨17,19,0,0,1⟩,⟨18,19,0,0,16⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem all_10_fast_1 : rows_10_chunk_1.all (fastRow3 decode 10) = true := by rfl
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem all_10 : rows_10.all (checkRow3 decode 10) = true := by
  apply fastRows3_sound
  change (rows_10_chunk_0 ++ rows_10_chunk_1).all (fastRow3 decode 10) = true
  simp only [List.all_append, all_10_fast_0, all_10_fast_1, Bool.true_and, Bool.and_true]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem keys_10 : rowKeys3 rows_10 = expected3 decode key W 10 :=
  keysFromList3_sound decode key W 10 rows_10 (by rfl)
theorem rejected_10 : ∀ b c : Fin 40, Norm3 decode key 10 b c → (10,b,c) ∉ W → ¬ Covers (SignedK (decode ∘ tuple3 10 b c)) :=
  checkedShard3 decode key W 10 rows_10 all_10 keys_10
end Erdos934.AbelianSix.ProofData.D6_N1_2_20

/- UNCOMPILED. 28 exact stored missing-shift witnesses. -/
namespace Erdos934.AbelianSix.ProofData.D6_N1_2_20
def rows_11 : List (RejectRow3 40) := [⟨12,13,0,0,4⟩,⟨12,14,0,0,1⟩,⟨12,15,0,0,1⟩,⟨12,16,0,0,1⟩,⟨12,17,0,0,1⟩,⟨12,18,0,0,14⟩,⟨12,19,0,0,1⟩,⟨13,14,0,0,1⟩,⟨13,15,0,0,1⟩,⟨13,16,0,0,1⟩,⟨13,17,0,0,1⟩,⟨13,18,0,0,1⟩,⟨13,19,0,0,14⟩,⟨14,15,0,0,8⟩,⟨14,16,0,0,18⟩,⟨14,17,0,0,1⟩,⟨14,18,0,0,1⟩,⟨14,19,0,0,1⟩,⟨15,16,0,0,1⟩,⟨15,17,0,0,18⟩,⟨15,18,0,0,1⟩,⟨15,19,0,0,1⟩,⟨16,17,0,0,12⟩,⟨16,18,0,0,1⟩,⟨16,19,0,0,1⟩,⟨17,18,0,0,1⟩,⟨17,19,0,0,1⟩,⟨18,19,0,0,16⟩]
private def rows_11_chunk_0 : List (RejectRow3 40) := [⟨12,13,0,0,4⟩,⟨12,14,0,0,1⟩,⟨12,15,0,0,1⟩,⟨12,16,0,0,1⟩,⟨12,17,0,0,1⟩,⟨12,18,0,0,14⟩,⟨12,19,0,0,1⟩,⟨13,14,0,0,1⟩,⟨13,15,0,0,1⟩,⟨13,16,0,0,1⟩,⟨13,17,0,0,1⟩,⟨13,18,0,0,1⟩,⟨13,19,0,0,14⟩,⟨14,15,0,0,8⟩,⟨14,16,0,0,18⟩,⟨14,17,0,0,1⟩,⟨14,18,0,0,1⟩,⟨14,19,0,0,1⟩,⟨15,16,0,0,1⟩,⟨15,17,0,0,18⟩,⟨15,18,0,0,1⟩,⟨15,19,0,0,1⟩,⟨16,17,0,0,12⟩,⟨16,18,0,0,1⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem all_11_fast_0 : rows_11_chunk_0.all (fastRow3 decode 11) = true := by rfl
private def rows_11_chunk_1 : List (RejectRow3 40) := [⟨16,19,0,0,1⟩,⟨17,18,0,0,1⟩,⟨17,19,0,0,1⟩,⟨18,19,0,0,16⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem all_11_fast_1 : rows_11_chunk_1.all (fastRow3 decode 11) = true := by rfl
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem all_11 : rows_11.all (checkRow3 decode 11) = true := by
  apply fastRows3_sound
  change (rows_11_chunk_0 ++ rows_11_chunk_1).all (fastRow3 decode 11) = true
  simp only [List.all_append, all_11_fast_0, all_11_fast_1, Bool.true_and, Bool.and_true]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem keys_11 : rowKeys3 rows_11 = expected3 decode key W 11 :=
  keysFromList3_sound decode key W 11 rows_11 (by rfl)
theorem rejected_11 : ∀ b c : Fin 40, Norm3 decode key 11 b c → (11,b,c) ∉ W → ¬ Covers (SignedK (decode ∘ tuple3 11 b c)) :=
  checkedShard3 decode key W 11 rows_11 all_11 keys_11
end Erdos934.AbelianSix.ProofData.D6_N1_2_20

