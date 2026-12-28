import KeyList
import Erdos934Cert.D6_N1_3_15_Base
/- UNCOMPILED. 91 exact stored missing-shift witnesses. -/
namespace Erdos934.AbelianSix.ProofData.D6_N1_3_15
def rows_9 : List (RejectRow3 45) := [⟨10,11,0,0,3⟩,⟨10,12,0,0,4⟩,⟨10,13,0,0,5⟩,⟨10,14,0,0,3⟩,⟨10,15,0,0,5⟩,⟨10,16,0,0,4⟩,⟨10,17,0,0,3⟩,⟨10,18,0,0,3⟩,⟨10,19,0,0,3⟩,⟨10,20,0,0,3⟩,⟨10,21,0,0,4⟩,⟨10,22,0,0,5⟩,⟨10,23,0,0,3⟩,⟨11,12,0,0,5⟩,⟨11,13,0,0,3⟩,⟨11,14,0,0,4⟩,⟨11,15,0,0,4⟩,⟨11,16,0,0,3⟩,⟨11,17,0,0,5⟩,⟨11,18,0,0,3⟩,⟨11,19,0,0,3⟩,⟨11,20,0,0,3⟩,⟨11,21,0,0,5⟩,⟨11,22,0,0,3⟩,⟨11,23,0,0,4⟩,⟨12,13,0,0,5⟩,⟨12,14,0,0,4⟩,⟨12,15,0,0,1⟩,⟨12,16,0,0,1⟩,⟨12,17,0,0,1⟩,⟨12,18,0,0,1⟩,⟨12,19,0,0,4⟩,⟨12,20,0,0,5⟩,⟨12,21,0,0,1⟩,⟨12,22,0,0,7⟩,⟨12,23,0,0,8⟩,⟨13,14,0,0,3⟩,⟨13,15,0,0,1⟩,⟨13,16,0,0,1⟩,⟨13,17,0,0,1⟩,⟨13,18,0,0,1⟩,⟨13,19,0,0,5⟩,⟨13,20,0,0,3⟩,⟨13,21,0,0,7⟩,⟨13,22,0,0,1⟩,⟨13,23,0,0,6⟩,⟨14,15,0,0,1⟩,⟨14,16,0,0,1⟩,⟨14,17,0,0,1⟩,⟨14,18,0,0,1⟩,⟨14,19,0,0,3⟩,⟨14,20,0,0,4⟩,⟨14,21,0,0,8⟩,⟨14,22,0,0,6⟩,⟨14,23,0,0,1⟩,⟨15,16,0,0,4⟩,⟨15,17,0,0,5⟩,⟨15,18,0,0,1⟩,⟨15,19,0,0,7⟩,⟨15,20,0,0,8⟩,⟨15,21,0,0,1⟩,⟨15,22,0,0,10⟩,⟨15,23,0,0,11⟩,⟨16,17,0,0,3⟩,⟨16,18,0,0,1⟩,⟨16,19,0,0,8⟩,⟨16,20,0,0,6⟩,⟨16,21,0,0,10⟩,⟨16,22,0,0,11⟩,⟨16,23,0,0,1⟩,⟨17,18,0,0,1⟩,⟨17,19,0,0,6⟩,⟨17,20,0,0,7⟩,⟨17,21,0,0,11⟩,⟨17,22,0,0,1⟩,⟨17,23,0,0,10⟩,⟨18,19,0,0,3⟩,⟨18,20,0,0,3⟩,⟨18,21,0,0,1⟩,⟨18,22,0,0,1⟩,⟨18,23,0,0,1⟩,⟨19,20,0,0,3⟩,⟨19,21,0,0,13⟩,⟨19,22,0,0,14⟩,⟨19,23,0,0,12⟩,⟨20,21,0,0,14⟩,⟨20,22,0,0,12⟩,⟨20,23,0,0,13⟩,⟨21,22,0,0,16⟩,⟨21,23,0,0,17⟩,⟨22,23,0,0,15⟩]
private def rows_9_chunk_0 : List (RejectRow3 45) := [⟨10,11,0,0,3⟩,⟨10,12,0,0,4⟩,⟨10,13,0,0,5⟩,⟨10,14,0,0,3⟩,⟨10,15,0,0,5⟩,⟨10,16,0,0,4⟩,⟨10,17,0,0,3⟩,⟨10,18,0,0,3⟩,⟨10,19,0,0,3⟩,⟨10,20,0,0,3⟩,⟨10,21,0,0,4⟩,⟨10,22,0,0,5⟩,⟨10,23,0,0,3⟩,⟨11,12,0,0,5⟩,⟨11,13,0,0,3⟩,⟨11,14,0,0,4⟩,⟨11,15,0,0,4⟩,⟨11,16,0,0,3⟩,⟨11,17,0,0,5⟩,⟨11,18,0,0,3⟩,⟨11,19,0,0,3⟩,⟨11,20,0,0,3⟩,⟨11,21,0,0,5⟩,⟨11,22,0,0,3⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem all_9_fast_0 : rows_9_chunk_0.all (fastRow3 decode 9) = true := by rfl
private def rows_9_chunk_1 : List (RejectRow3 45) := [⟨11,23,0,0,4⟩,⟨12,13,0,0,5⟩,⟨12,14,0,0,4⟩,⟨12,15,0,0,1⟩,⟨12,16,0,0,1⟩,⟨12,17,0,0,1⟩,⟨12,18,0,0,1⟩,⟨12,19,0,0,4⟩,⟨12,20,0,0,5⟩,⟨12,21,0,0,1⟩,⟨12,22,0,0,7⟩,⟨12,23,0,0,8⟩,⟨13,14,0,0,3⟩,⟨13,15,0,0,1⟩,⟨13,16,0,0,1⟩,⟨13,17,0,0,1⟩,⟨13,18,0,0,1⟩,⟨13,19,0,0,5⟩,⟨13,20,0,0,3⟩,⟨13,21,0,0,7⟩,⟨13,22,0,0,1⟩,⟨13,23,0,0,6⟩,⟨14,15,0,0,1⟩,⟨14,16,0,0,1⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem all_9_fast_1 : rows_9_chunk_1.all (fastRow3 decode 9) = true := by rfl
private def rows_9_chunk_2 : List (RejectRow3 45) := [⟨14,17,0,0,1⟩,⟨14,18,0,0,1⟩,⟨14,19,0,0,3⟩,⟨14,20,0,0,4⟩,⟨14,21,0,0,8⟩,⟨14,22,0,0,6⟩,⟨14,23,0,0,1⟩,⟨15,16,0,0,4⟩,⟨15,17,0,0,5⟩,⟨15,18,0,0,1⟩,⟨15,19,0,0,7⟩,⟨15,20,0,0,8⟩,⟨15,21,0,0,1⟩,⟨15,22,0,0,10⟩,⟨15,23,0,0,11⟩,⟨16,17,0,0,3⟩,⟨16,18,0,0,1⟩,⟨16,19,0,0,8⟩,⟨16,20,0,0,6⟩,⟨16,21,0,0,10⟩,⟨16,22,0,0,11⟩,⟨16,23,0,0,1⟩,⟨17,18,0,0,1⟩,⟨17,19,0,0,6⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem all_9_fast_2 : rows_9_chunk_2.all (fastRow3 decode 9) = true := by rfl
private def rows_9_chunk_3 : List (RejectRow3 45) := [⟨17,20,0,0,7⟩,⟨17,21,0,0,11⟩,⟨17,22,0,0,1⟩,⟨17,23,0,0,10⟩,⟨18,19,0,0,3⟩,⟨18,20,0,0,3⟩,⟨18,21,0,0,1⟩,⟨18,22,0,0,1⟩,⟨18,23,0,0,1⟩,⟨19,20,0,0,3⟩,⟨19,21,0,0,13⟩,⟨19,22,0,0,14⟩,⟨19,23,0,0,12⟩,⟨20,21,0,0,14⟩,⟨20,22,0,0,12⟩,⟨20,23,0,0,13⟩,⟨21,22,0,0,16⟩,⟨21,23,0,0,17⟩,⟨22,23,0,0,15⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem all_9_fast_3 : rows_9_chunk_3.all (fastRow3 decode 9) = true := by rfl
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem all_9 : rows_9.all (checkRow3 decode 9) = true := by
  apply fastRows3_sound
  change (rows_9_chunk_0 ++ rows_9_chunk_1 ++ rows_9_chunk_2 ++ rows_9_chunk_3).all (fastRow3 decode 9) = true
  simp only [List.all_append, all_9_fast_0, all_9_fast_1, all_9_fast_2, all_9_fast_3, Bool.true_and, Bool.and_true]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem keys_9 : rowKeys3 rows_9 = expected3 decode key W 9 :=
  keysFromList3_sound decode key W 9 rows_9 (by rfl)
theorem rejected_9 : ∀ b c : Fin 45, Norm3 decode key 9 b c → (9,b,c) ∉ W → ¬ Covers (SignedK (decode ∘ tuple3 9 b c)) :=
  checkedShard3 decode key W 9 rows_9 all_9 keys_9
end Erdos934.AbelianSix.ProofData.D6_N1_3_15

/- UNCOMPILED. 78 exact stored missing-shift witnesses. -/
namespace Erdos934.AbelianSix.ProofData.D6_N1_3_15
def rows_10 : List (RejectRow3 45) := [⟨11,12,0,0,3⟩,⟨11,13,0,0,4⟩,⟨11,14,0,0,5⟩,⟨11,15,0,0,4⟩,⟨11,16,0,0,3⟩,⟨11,17,0,0,5⟩,⟨11,18,0,0,3⟩,⟨11,19,0,0,3⟩,⟨11,20,0,0,3⟩,⟨11,21,0,0,5⟩,⟨11,22,0,0,3⟩,⟨11,23,0,0,4⟩,⟨12,13,0,0,4⟩,⟨12,14,0,0,3⟩,⟨12,15,0,0,1⟩,⟨12,16,0,0,1⟩,⟨12,17,0,0,1⟩,⟨12,18,0,0,3⟩,⟨12,19,0,0,4⟩,⟨12,20,0,0,3⟩,⟨12,21,0,0,6⟩,⟨12,22,0,0,1⟩,⟨12,23,0,0,4⟩,⟨13,14,0,0,5⟩,⟨13,15,0,0,1⟩,⟨13,16,0,0,1⟩,⟨13,17,0,0,1⟩,⟨13,18,0,0,4⟩,⟨13,19,0,0,5⟩,⟨13,20,0,0,4⟩,⟨13,21,0,0,5⟩,⟨13,22,0,0,8⟩,⟨13,23,0,0,1⟩,⟨14,15,0,0,1⟩,⟨14,16,0,0,1⟩,⟨14,17,0,0,1⟩,⟨14,18,0,0,5⟩,⟨14,19,0,0,3⟩,⟨14,20,0,0,3⟩,⟨14,21,0,0,1⟩,⟨14,22,0,0,3⟩,⟨14,23,0,0,7⟩,⟨15,16,0,0,3⟩,⟨15,17,0,0,4⟩,⟨15,18,0,0,4⟩,⟨15,19,0,0,3⟩,⟨15,20,0,0,4⟩,⟨15,21,0,0,11⟩,⟨15,22,0,0,9⟩,⟨15,23,0,0,1⟩,⟨16,17,0,0,5⟩,⟨16,18,0,0,3⟩,⟨16,19,0,0,5⟩,⟨16,20,0,0,3⟩,⟨16,21,0,0,9⟩,⟨16,22,0,0,1⟩,⟨16,23,0,0,11⟩,⟨17,18,0,0,5⟩,⟨17,19,0,0,4⟩,⟨17,20,0,0,5⟩,⟨17,21,0,0,1⟩,⟨17,22,0,0,11⟩,⟨17,23,0,0,9⟩,⟨18,19,0,0,3⟩,⟨18,20,0,0,3⟩,⟨18,21,0,0,5⟩,⟨18,22,0,0,3⟩,⟨18,23,0,0,4⟩,⟨19,20,0,0,3⟩,⟨19,21,0,0,6⟩,⟨19,22,0,0,8⟩,⟨19,23,0,0,7⟩,⟨20,21,0,0,5⟩,⟨20,22,0,0,3⟩,⟨20,23,0,0,4⟩,⟨21,22,0,0,15⟩,⟨21,23,0,0,16⟩,⟨22,23,0,0,17⟩]
private def rows_10_chunk_0 : List (RejectRow3 45) := [⟨11,12,0,0,3⟩,⟨11,13,0,0,4⟩,⟨11,14,0,0,5⟩,⟨11,15,0,0,4⟩,⟨11,16,0,0,3⟩,⟨11,17,0,0,5⟩,⟨11,18,0,0,3⟩,⟨11,19,0,0,3⟩,⟨11,20,0,0,3⟩,⟨11,21,0,0,5⟩,⟨11,22,0,0,3⟩,⟨11,23,0,0,4⟩,⟨12,13,0,0,4⟩,⟨12,14,0,0,3⟩,⟨12,15,0,0,1⟩,⟨12,16,0,0,1⟩,⟨12,17,0,0,1⟩,⟨12,18,0,0,3⟩,⟨12,19,0,0,4⟩,⟨12,20,0,0,3⟩,⟨12,21,0,0,6⟩,⟨12,22,0,0,1⟩,⟨12,23,0,0,4⟩,⟨13,14,0,0,5⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem all_10_fast_0 : rows_10_chunk_0.all (fastRow3 decode 10) = true := by rfl
private def rows_10_chunk_1 : List (RejectRow3 45) := [⟨13,15,0,0,1⟩,⟨13,16,0,0,1⟩,⟨13,17,0,0,1⟩,⟨13,18,0,0,4⟩,⟨13,19,0,0,5⟩,⟨13,20,0,0,4⟩,⟨13,21,0,0,5⟩,⟨13,22,0,0,8⟩,⟨13,23,0,0,1⟩,⟨14,15,0,0,1⟩,⟨14,16,0,0,1⟩,⟨14,17,0,0,1⟩,⟨14,18,0,0,5⟩,⟨14,19,0,0,3⟩,⟨14,20,0,0,3⟩,⟨14,21,0,0,1⟩,⟨14,22,0,0,3⟩,⟨14,23,0,0,7⟩,⟨15,16,0,0,3⟩,⟨15,17,0,0,4⟩,⟨15,18,0,0,4⟩,⟨15,19,0,0,3⟩,⟨15,20,0,0,4⟩,⟨15,21,0,0,11⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem all_10_fast_1 : rows_10_chunk_1.all (fastRow3 decode 10) = true := by rfl
private def rows_10_chunk_2 : List (RejectRow3 45) := [⟨15,22,0,0,9⟩,⟨15,23,0,0,1⟩,⟨16,17,0,0,5⟩,⟨16,18,0,0,3⟩,⟨16,19,0,0,5⟩,⟨16,20,0,0,3⟩,⟨16,21,0,0,9⟩,⟨16,22,0,0,1⟩,⟨16,23,0,0,11⟩,⟨17,18,0,0,5⟩,⟨17,19,0,0,4⟩,⟨17,20,0,0,5⟩,⟨17,21,0,0,1⟩,⟨17,22,0,0,11⟩,⟨17,23,0,0,9⟩,⟨18,19,0,0,3⟩,⟨18,20,0,0,3⟩,⟨18,21,0,0,5⟩,⟨18,22,0,0,3⟩,⟨18,23,0,0,4⟩,⟨19,20,0,0,3⟩,⟨19,21,0,0,6⟩,⟨19,22,0,0,8⟩,⟨19,23,0,0,7⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem all_10_fast_2 : rows_10_chunk_2.all (fastRow3 decode 10) = true := by rfl
private def rows_10_chunk_3 : List (RejectRow3 45) := [⟨20,21,0,0,5⟩,⟨20,22,0,0,3⟩,⟨20,23,0,0,4⟩,⟨21,22,0,0,15⟩,⟨21,23,0,0,16⟩,⟨22,23,0,0,17⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem all_10_fast_3 : rows_10_chunk_3.all (fastRow3 decode 10) = true := by rfl
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem all_10 : rows_10.all (checkRow3 decode 10) = true := by
  apply fastRows3_sound
  change (rows_10_chunk_0 ++ rows_10_chunk_1 ++ rows_10_chunk_2 ++ rows_10_chunk_3).all (fastRow3 decode 10) = true
  simp only [List.all_append, all_10_fast_0, all_10_fast_1, all_10_fast_2, all_10_fast_3, Bool.true_and, Bool.and_true]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem keys_10 : rowKeys3 rows_10 = expected3 decode key W 10 :=
  keysFromList3_sound decode key W 10 rows_10 (by rfl)
theorem rejected_10 : ∀ b c : Fin 45, Norm3 decode key 10 b c → (10,b,c) ∉ W → ¬ Covers (SignedK (decode ∘ tuple3 10 b c)) :=
  checkedShard3 decode key W 10 rows_10 all_10 keys_10
end Erdos934.AbelianSix.ProofData.D6_N1_3_15

/- UNCOMPILED. 66 exact stored missing-shift witnesses. -/
namespace Erdos934.AbelianSix.ProofData.D6_N1_3_15
def rows_11 : List (RejectRow3 45) := [⟨12,13,0,0,3⟩,⟨12,14,0,0,5⟩,⟨12,15,0,0,1⟩,⟨12,16,0,0,1⟩,⟨12,17,0,0,1⟩,⟨12,18,0,0,3⟩,⟨12,19,0,0,3⟩,⟨12,20,0,0,5⟩,⟨12,21,0,0,6⟩,⟨12,22,0,0,5⟩,⟨12,23,0,0,1⟩,⟨13,14,0,0,4⟩,⟨13,15,0,0,1⟩,⟨13,16,0,0,1⟩,⟨13,17,0,0,1⟩,⟨13,18,0,0,4⟩,⟨13,19,0,0,3⟩,⟨13,20,0,0,3⟩,⟨13,21,0,0,1⟩,⟨13,22,0,0,8⟩,⟨13,23,0,0,3⟩,⟨14,15,0,0,1⟩,⟨14,16,0,0,1⟩,⟨14,17,0,0,1⟩,⟨14,18,0,0,5⟩,⟨14,19,0,0,4⟩,⟨14,20,0,0,4⟩,⟨14,21,0,0,4⟩,⟨14,22,0,0,1⟩,⟨14,23,0,0,7⟩,⟨15,16,0,0,5⟩,⟨15,17,0,0,3⟩,⟨15,18,0,0,5⟩,⟨15,19,0,0,5⟩,⟨15,20,0,0,3⟩,⟨15,21,0,0,10⟩,⟨15,22,0,0,1⟩,⟨15,23,0,0,9⟩,⟨16,17,0,0,4⟩,⟨16,18,0,0,4⟩,⟨16,19,0,0,4⟩,⟨16,20,0,0,5⟩,⟨16,21,0,0,1⟩,⟨16,22,0,0,9⟩,⟨16,23,0,0,10⟩,⟨17,18,0,0,3⟩,⟨17,19,0,0,3⟩,⟨17,20,0,0,4⟩,⟨17,21,0,0,9⟩,⟨17,22,0,0,10⟩,⟨17,23,0,0,1⟩,⟨18,19,0,0,3⟩,⟨18,20,0,0,3⟩,⟨18,21,0,0,4⟩,⟨18,22,0,0,5⟩,⟨18,23,0,0,3⟩,⟨19,20,0,0,3⟩,⟨19,21,0,0,4⟩,⟨19,22,0,0,5⟩,⟨19,23,0,0,3⟩,⟨20,21,0,0,6⟩,⟨20,22,0,0,8⟩,⟨20,23,0,0,7⟩,⟨21,22,0,0,17⟩,⟨21,23,0,0,15⟩,⟨22,23,0,0,16⟩]
private def rows_11_chunk_0 : List (RejectRow3 45) := [⟨12,13,0,0,3⟩,⟨12,14,0,0,5⟩,⟨12,15,0,0,1⟩,⟨12,16,0,0,1⟩,⟨12,17,0,0,1⟩,⟨12,18,0,0,3⟩,⟨12,19,0,0,3⟩,⟨12,20,0,0,5⟩,⟨12,21,0,0,6⟩,⟨12,22,0,0,5⟩,⟨12,23,0,0,1⟩,⟨13,14,0,0,4⟩,⟨13,15,0,0,1⟩,⟨13,16,0,0,1⟩,⟨13,17,0,0,1⟩,⟨13,18,0,0,4⟩,⟨13,19,0,0,3⟩,⟨13,20,0,0,3⟩,⟨13,21,0,0,1⟩,⟨13,22,0,0,8⟩,⟨13,23,0,0,3⟩,⟨14,15,0,0,1⟩,⟨14,16,0,0,1⟩,⟨14,17,0,0,1⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem all_11_fast_0 : rows_11_chunk_0.all (fastRow3 decode 11) = true := by rfl
private def rows_11_chunk_1 : List (RejectRow3 45) := [⟨14,18,0,0,5⟩,⟨14,19,0,0,4⟩,⟨14,20,0,0,4⟩,⟨14,21,0,0,4⟩,⟨14,22,0,0,1⟩,⟨14,23,0,0,7⟩,⟨15,16,0,0,5⟩,⟨15,17,0,0,3⟩,⟨15,18,0,0,5⟩,⟨15,19,0,0,5⟩,⟨15,20,0,0,3⟩,⟨15,21,0,0,10⟩,⟨15,22,0,0,1⟩,⟨15,23,0,0,9⟩,⟨16,17,0,0,4⟩,⟨16,18,0,0,4⟩,⟨16,19,0,0,4⟩,⟨16,20,0,0,5⟩,⟨16,21,0,0,1⟩,⟨16,22,0,0,9⟩,⟨16,23,0,0,10⟩,⟨17,18,0,0,3⟩,⟨17,19,0,0,3⟩,⟨17,20,0,0,4⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem all_11_fast_1 : rows_11_chunk_1.all (fastRow3 decode 11) = true := by rfl
private def rows_11_chunk_2 : List (RejectRow3 45) := [⟨17,21,0,0,9⟩,⟨17,22,0,0,10⟩,⟨17,23,0,0,1⟩,⟨18,19,0,0,3⟩,⟨18,20,0,0,3⟩,⟨18,21,0,0,4⟩,⟨18,22,0,0,5⟩,⟨18,23,0,0,3⟩,⟨19,20,0,0,3⟩,⟨19,21,0,0,4⟩,⟨19,22,0,0,5⟩,⟨19,23,0,0,3⟩,⟨20,21,0,0,6⟩,⟨20,22,0,0,8⟩,⟨20,23,0,0,7⟩,⟨21,22,0,0,17⟩,⟨21,23,0,0,15⟩,⟨22,23,0,0,16⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem all_11_fast_2 : rows_11_chunk_2.all (fastRow3 decode 11) = true := by rfl
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem all_11 : rows_11.all (checkRow3 decode 11) = true := by
  apply fastRows3_sound
  change (rows_11_chunk_0 ++ rows_11_chunk_1 ++ rows_11_chunk_2).all (fastRow3 decode 11) = true
  simp only [List.all_append, all_11_fast_0, all_11_fast_1, all_11_fast_2, Bool.true_and, Bool.and_true]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem keys_11 : rowKeys3 rows_11 = expected3 decode key W 11 :=
  keysFromList3_sound decode key W 11 rows_11 (by rfl)
theorem rejected_11 : ∀ b c : Fin 45, Norm3 decode key 11 b c → (11,b,c) ∉ W → ¬ Covers (SignedK (decode ∘ tuple3 11 b c)) :=
  checkedShard3 decode key W 11 rows_11 all_11 keys_11
end Erdos934.AbelianSix.ProofData.D6_N1_3_15

/- UNCOMPILED. 55 exact stored missing-shift witnesses. -/
namespace Erdos934.AbelianSix.ProofData.D6_N1_3_15
def rows_12 : List (RejectRow3 45) := [⟨13,14,0,0,3⟩,⟨13,15,0,0,4⟩,⟨13,16,0,0,5⟩,⟨13,17,0,0,3⟩,⟨13,18,0,0,4⟩,⟨13,19,0,0,3⟩,⟨13,20,0,0,5⟩,⟨13,21,0,0,5⟩,⟨13,22,0,0,6⟩,⟨13,23,0,0,3⟩,⟨14,15,0,0,5⟩,⟨14,16,0,0,3⟩,⟨14,17,0,0,4⟩,⟨14,18,0,0,5⟩,⟨14,19,0,0,4⟩,⟨14,20,0,0,3⟩,⟨14,21,0,0,4⟩,⟨14,22,0,0,3⟩,⟨14,23,0,0,6⟩,⟨15,16,0,0,7⟩,⟨15,17,0,0,8⟩,⟨15,18,0,0,1⟩,⟨15,19,0,0,13⟩,⟨15,20,0,0,14⟩,⟨15,21,0,0,1⟩,⟨15,22,0,0,13⟩,⟨15,23,0,0,14⟩,⟨16,17,0,0,6⟩,⟨16,18,0,0,7⟩,⟨16,19,0,0,6⟩,⟨16,20,0,0,1⟩,⟨16,21,0,0,1⟩,⟨16,22,0,0,3⟩,⟨16,23,0,0,6⟩,⟨17,18,0,0,8⟩,⟨17,19,0,0,1⟩,⟨17,20,0,0,6⟩,⟨17,21,0,0,1⟩,⟨17,22,0,0,6⟩,⟨17,23,0,0,3⟩,⟨18,19,0,0,16⟩,⟨18,20,0,0,17⟩,⟨18,21,0,0,1⟩,⟨18,22,0,0,13⟩,⟨18,23,0,0,14⟩,⟨19,20,0,0,6⟩,⟨19,21,0,0,1⟩,⟨19,22,0,0,6⟩,⟨19,23,0,0,3⟩,⟨20,21,0,0,1⟩,⟨20,22,0,0,3⟩,⟨20,23,0,0,6⟩,⟨21,22,0,0,6⟩,⟨21,23,0,0,6⟩,⟨22,23,0,0,6⟩]
private def rows_12_chunk_0 : List (RejectRow3 45) := [⟨13,14,0,0,3⟩,⟨13,15,0,0,4⟩,⟨13,16,0,0,5⟩,⟨13,17,0,0,3⟩,⟨13,18,0,0,4⟩,⟨13,19,0,0,3⟩,⟨13,20,0,0,5⟩,⟨13,21,0,0,5⟩,⟨13,22,0,0,6⟩,⟨13,23,0,0,3⟩,⟨14,15,0,0,5⟩,⟨14,16,0,0,3⟩,⟨14,17,0,0,4⟩,⟨14,18,0,0,5⟩,⟨14,19,0,0,4⟩,⟨14,20,0,0,3⟩,⟨14,21,0,0,4⟩,⟨14,22,0,0,3⟩,⟨14,23,0,0,6⟩,⟨15,16,0,0,7⟩,⟨15,17,0,0,8⟩,⟨15,18,0,0,1⟩,⟨15,19,0,0,13⟩,⟨15,20,0,0,14⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem all_12_fast_0 : rows_12_chunk_0.all (fastRow3 decode 12) = true := by rfl
private def rows_12_chunk_1 : List (RejectRow3 45) := [⟨15,21,0,0,1⟩,⟨15,22,0,0,13⟩,⟨15,23,0,0,14⟩,⟨16,17,0,0,6⟩,⟨16,18,0,0,7⟩,⟨16,19,0,0,6⟩,⟨16,20,0,0,1⟩,⟨16,21,0,0,1⟩,⟨16,22,0,0,3⟩,⟨16,23,0,0,6⟩,⟨17,18,0,0,8⟩,⟨17,19,0,0,1⟩,⟨17,20,0,0,6⟩,⟨17,21,0,0,1⟩,⟨17,22,0,0,6⟩,⟨17,23,0,0,3⟩,⟨18,19,0,0,16⟩,⟨18,20,0,0,17⟩,⟨18,21,0,0,1⟩,⟨18,22,0,0,13⟩,⟨18,23,0,0,14⟩,⟨19,20,0,0,6⟩,⟨19,21,0,0,1⟩,⟨19,22,0,0,6⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem all_12_fast_1 : rows_12_chunk_1.all (fastRow3 decode 12) = true := by rfl
private def rows_12_chunk_2 : List (RejectRow3 45) := [⟨19,23,0,0,3⟩,⟨20,21,0,0,1⟩,⟨20,22,0,0,3⟩,⟨20,23,0,0,6⟩,⟨21,22,0,0,6⟩,⟨21,23,0,0,6⟩,⟨22,23,0,0,6⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem all_12_fast_2 : rows_12_chunk_2.all (fastRow3 decode 12) = true := by rfl
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem all_12 : rows_12.all (checkRow3 decode 12) = true := by
  apply fastRows3_sound
  change (rows_12_chunk_0 ++ rows_12_chunk_1 ++ rows_12_chunk_2).all (fastRow3 decode 12) = true
  simp only [List.all_append, all_12_fast_0, all_12_fast_1, all_12_fast_2, Bool.true_and, Bool.and_true]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem keys_12 : rowKeys3 rows_12 = expected3 decode key W 12 :=
  keysFromList3_sound decode key W 12 rows_12 (by rfl)
theorem rejected_12 : ∀ b c : Fin 45, Norm3 decode key 12 b c → (12,b,c) ∉ W → ¬ Covers (SignedK (decode ∘ tuple3 12 b c)) :=
  checkedShard3 decode key W 12 rows_12 all_12 keys_12
end Erdos934.AbelianSix.ProofData.D6_N1_3_15

/- UNCOMPILED. 45 exact stored missing-shift witnesses. -/
namespace Erdos934.AbelianSix.ProofData.D6_N1_3_15
def rows_13 : List (RejectRow3 45) := [⟨14,15,0,0,3⟩,⟨14,16,0,0,4⟩,⟨14,17,0,0,5⟩,⟨14,18,0,0,5⟩,⟨14,19,0,0,4⟩,⟨14,20,0,0,3⟩,⟨14,21,0,0,4⟩,⟨14,22,0,0,3⟩,⟨14,23,0,0,6⟩,⟨15,16,0,0,8⟩,⟨15,17,0,0,6⟩,⟨15,18,0,0,6⟩,⟨15,19,0,0,8⟩,⟨15,20,0,0,1⟩,⟨15,21,0,0,8⟩,⟨15,22,0,0,1⟩,⟨15,23,0,0,4⟩,⟨16,17,0,0,7⟩,⟨16,18,0,0,7⟩,⟨16,19,0,0,1⟩,⟨16,20,0,0,8⟩,⟨16,21,0,0,4⟩,⟨16,22,0,0,1⟩,⟨16,23,0,0,8⟩,⟨17,18,0,0,1⟩,⟨17,19,0,0,14⟩,⟨17,20,0,0,12⟩,⟨17,21,0,0,12⟩,⟨17,22,0,0,1⟩,⟨17,23,0,0,14⟩,⟨18,19,0,0,15⟩,⟨18,20,0,0,16⟩,⟨18,21,0,0,12⟩,⟨18,22,0,0,1⟩,⟨18,23,0,0,14⟩,⟨19,20,0,0,8⟩,⟨19,21,0,0,4⟩,⟨19,22,0,0,1⟩,⟨19,23,0,0,8⟩,⟨20,21,0,0,8⟩,⟨20,22,0,0,1⟩,⟨20,23,0,0,4⟩,⟨21,22,0,0,6⟩,⟨21,23,0,0,6⟩,⟨22,23,0,0,6⟩]
private def rows_13_chunk_0 : List (RejectRow3 45) := [⟨14,15,0,0,3⟩,⟨14,16,0,0,4⟩,⟨14,17,0,0,5⟩,⟨14,18,0,0,5⟩,⟨14,19,0,0,4⟩,⟨14,20,0,0,3⟩,⟨14,21,0,0,4⟩,⟨14,22,0,0,3⟩,⟨14,23,0,0,6⟩,⟨15,16,0,0,8⟩,⟨15,17,0,0,6⟩,⟨15,18,0,0,6⟩,⟨15,19,0,0,8⟩,⟨15,20,0,0,1⟩,⟨15,21,0,0,8⟩,⟨15,22,0,0,1⟩,⟨15,23,0,0,4⟩,⟨16,17,0,0,7⟩,⟨16,18,0,0,7⟩,⟨16,19,0,0,1⟩,⟨16,20,0,0,8⟩,⟨16,21,0,0,4⟩,⟨16,22,0,0,1⟩,⟨16,23,0,0,8⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem all_13_fast_0 : rows_13_chunk_0.all (fastRow3 decode 13) = true := by rfl
private def rows_13_chunk_1 : List (RejectRow3 45) := [⟨17,18,0,0,1⟩,⟨17,19,0,0,14⟩,⟨17,20,0,0,12⟩,⟨17,21,0,0,12⟩,⟨17,22,0,0,1⟩,⟨17,23,0,0,14⟩,⟨18,19,0,0,15⟩,⟨18,20,0,0,16⟩,⟨18,21,0,0,12⟩,⟨18,22,0,0,1⟩,⟨18,23,0,0,14⟩,⟨19,20,0,0,8⟩,⟨19,21,0,0,4⟩,⟨19,22,0,0,1⟩,⟨19,23,0,0,8⟩,⟨20,21,0,0,8⟩,⟨20,22,0,0,1⟩,⟨20,23,0,0,4⟩,⟨21,22,0,0,6⟩,⟨21,23,0,0,6⟩,⟨22,23,0,0,6⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem all_13_fast_1 : rows_13_chunk_1.all (fastRow3 decode 13) = true := by rfl
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem all_13 : rows_13.all (checkRow3 decode 13) = true := by
  apply fastRows3_sound
  change (rows_13_chunk_0 ++ rows_13_chunk_1).all (fastRow3 decode 13) = true
  simp only [List.all_append, all_13_fast_0, all_13_fast_1, Bool.true_and, Bool.and_true]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem keys_13 : rowKeys3 rows_13 = expected3 decode key W 13 :=
  keysFromList3_sound decode key W 13 rows_13 (by rfl)
theorem rejected_13 : ∀ b c : Fin 45, Norm3 decode key 13 b c → (13,b,c) ∉ W → ¬ Covers (SignedK (decode ∘ tuple3 13 b c)) :=
  checkedShard3 decode key W 13 rows_13 all_13 keys_13
end Erdos934.AbelianSix.ProofData.D6_N1_3_15

/- UNCOMPILED. 36 exact stored missing-shift witnesses. -/
namespace Erdos934.AbelianSix.ProofData.D6_N1_3_15
def rows_14 : List (RejectRow3 45) := [⟨15,16,0,0,6⟩,⟨15,17,0,0,7⟩,⟨15,18,0,0,6⟩,⟨15,19,0,0,1⟩,⟨15,20,0,0,7⟩,⟨15,21,0,0,7⟩,⟨15,22,0,0,5⟩,⟨15,23,0,0,1⟩,⟨16,17,0,0,8⟩,⟨16,18,0,0,1⟩,⟨16,19,0,0,12⟩,⟨16,20,0,0,13⟩,⟨16,21,0,0,12⟩,⟨16,22,0,0,13⟩,⟨16,23,0,0,1⟩,⟨17,18,0,0,8⟩,⟨17,19,0,0,7⟩,⟨17,20,0,0,1⟩,⟨17,21,0,0,5⟩,⟨17,22,0,0,7⟩,⟨17,23,0,0,1⟩,⟨18,19,0,0,17⟩,⟨18,20,0,0,15⟩,⟨18,21,0,0,12⟩,⟨18,22,0,0,13⟩,⟨18,23,0,0,1⟩,⟨19,20,0,0,7⟩,⟨19,21,0,0,7⟩,⟨19,22,0,0,5⟩,⟨19,23,0,0,1⟩,⟨20,21,0,0,5⟩,⟨20,22,0,0,7⟩,⟨20,23,0,0,1⟩,⟨21,22,0,0,6⟩,⟨21,23,0,0,6⟩,⟨22,23,0,0,6⟩]
private def rows_14_chunk_0 : List (RejectRow3 45) := [⟨15,16,0,0,6⟩,⟨15,17,0,0,7⟩,⟨15,18,0,0,6⟩,⟨15,19,0,0,1⟩,⟨15,20,0,0,7⟩,⟨15,21,0,0,7⟩,⟨15,22,0,0,5⟩,⟨15,23,0,0,1⟩,⟨16,17,0,0,8⟩,⟨16,18,0,0,1⟩,⟨16,19,0,0,12⟩,⟨16,20,0,0,13⟩,⟨16,21,0,0,12⟩,⟨16,22,0,0,13⟩,⟨16,23,0,0,1⟩,⟨17,18,0,0,8⟩,⟨17,19,0,0,7⟩,⟨17,20,0,0,1⟩,⟨17,21,0,0,5⟩,⟨17,22,0,0,7⟩,⟨17,23,0,0,1⟩,⟨18,19,0,0,17⟩,⟨18,20,0,0,15⟩,⟨18,21,0,0,12⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem all_14_fast_0 : rows_14_chunk_0.all (fastRow3 decode 14) = true := by rfl
private def rows_14_chunk_1 : List (RejectRow3 45) := [⟨18,22,0,0,13⟩,⟨18,23,0,0,1⟩,⟨19,20,0,0,7⟩,⟨19,21,0,0,7⟩,⟨19,22,0,0,5⟩,⟨19,23,0,0,1⟩,⟨20,21,0,0,5⟩,⟨20,22,0,0,7⟩,⟨20,23,0,0,1⟩,⟨21,22,0,0,6⟩,⟨21,23,0,0,6⟩,⟨22,23,0,0,6⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem all_14_fast_1 : rows_14_chunk_1.all (fastRow3 decode 14) = true := by rfl
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem all_14 : rows_14.all (checkRow3 decode 14) = true := by
  apply fastRows3_sound
  change (rows_14_chunk_0 ++ rows_14_chunk_1).all (fastRow3 decode 14) = true
  simp only [List.all_append, all_14_fast_0, all_14_fast_1, Bool.true_and, Bool.and_true]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem keys_14 : rowKeys3 rows_14 = expected3 decode key W 14 :=
  keysFromList3_sound decode key W 14 rows_14 (by rfl)
theorem rejected_14 : ∀ b c : Fin 45, Norm3 decode key 14 b c → (14,b,c) ∉ W → ¬ Covers (SignedK (decode ∘ tuple3 14 b c)) :=
  checkedShard3 decode key W 14 rows_14 all_14 keys_14
end Erdos934.AbelianSix.ProofData.D6_N1_3_15

/- UNCOMPILED. 28 exact stored missing-shift witnesses. -/
namespace Erdos934.AbelianSix.ProofData.D6_N1_3_15
def rows_15 : List (RejectRow3 45) := [⟨16,17,0,0,3⟩,⟨16,18,0,0,7⟩,⟨16,19,0,0,6⟩,⟨16,20,0,0,6⟩,⟨16,21,0,0,4⟩,⟨16,22,0,0,3⟩,⟨16,23,0,0,3⟩,⟨17,18,0,0,7⟩,⟨17,19,0,0,6⟩,⟨17,20,0,0,6⟩,⟨17,21,0,0,4⟩,⟨17,22,0,0,3⟩,⟨17,23,0,0,3⟩,⟨18,19,0,0,5⟩,⟨18,20,0,0,4⟩,⟨18,21,0,0,1⟩,⟨18,22,0,0,1⟩,⟨18,23,0,0,1⟩,⟨19,20,0,0,3⟩,⟨19,21,0,0,1⟩,⟨19,22,0,0,1⟩,⟨19,23,0,0,1⟩,⟨20,21,0,0,1⟩,⟨20,22,0,0,1⟩,⟨20,23,0,0,1⟩,⟨21,22,0,0,8⟩,⟨21,23,0,0,7⟩,⟨22,23,0,0,6⟩]
private def rows_15_chunk_0 : List (RejectRow3 45) := [⟨16,17,0,0,3⟩,⟨16,18,0,0,7⟩,⟨16,19,0,0,6⟩,⟨16,20,0,0,6⟩,⟨16,21,0,0,4⟩,⟨16,22,0,0,3⟩,⟨16,23,0,0,3⟩,⟨17,18,0,0,7⟩,⟨17,19,0,0,6⟩,⟨17,20,0,0,6⟩,⟨17,21,0,0,4⟩,⟨17,22,0,0,3⟩,⟨17,23,0,0,3⟩,⟨18,19,0,0,5⟩,⟨18,20,0,0,4⟩,⟨18,21,0,0,1⟩,⟨18,22,0,0,1⟩,⟨18,23,0,0,1⟩,⟨19,20,0,0,3⟩,⟨19,21,0,0,1⟩,⟨19,22,0,0,1⟩,⟨19,23,0,0,1⟩,⟨20,21,0,0,1⟩,⟨20,22,0,0,1⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem all_15_fast_0 : rows_15_chunk_0.all (fastRow3 decode 15) = true := by rfl
private def rows_15_chunk_1 : List (RejectRow3 45) := [⟨20,23,0,0,1⟩,⟨21,22,0,0,8⟩,⟨21,23,0,0,7⟩,⟨22,23,0,0,6⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem all_15_fast_1 : rows_15_chunk_1.all (fastRow3 decode 15) = true := by rfl
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem all_15 : rows_15.all (checkRow3 decode 15) = true := by
  apply fastRows3_sound
  change (rows_15_chunk_0 ++ rows_15_chunk_1).all (fastRow3 decode 15) = true
  simp only [List.all_append, all_15_fast_0, all_15_fast_1, Bool.true_and, Bool.and_true]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem keys_15 : rowKeys3 rows_15 = expected3 decode key W 15 :=
  keysFromList3_sound decode key W 15 rows_15 (by rfl)
theorem rejected_15 : ∀ b c : Fin 45, Norm3 decode key 15 b c → (15,b,c) ∉ W → ¬ Covers (SignedK (decode ∘ tuple3 15 b c)) :=
  checkedShard3 decode key W 15 rows_15 all_15 keys_15
end Erdos934.AbelianSix.ProofData.D6_N1_3_15

