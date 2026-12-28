import KeyList
import Erdos934Cert.D6_N1_5_10_Base
/- UNCOMPILED. 91 exact stored missing-shift witnesses. -/
namespace Erdos934.AbelianSix.ProofData.D6_N1_5_10
def rows_12 : List (RejectRow3 50) := [⟨13,14,0,0,5⟩,⟨13,15,0,0,2⟩,⟨13,16,0,0,2⟩,⟨13,17,0,0,2⟩,⟨13,18,0,0,2⟩,⟨13,19,0,0,2⟩,⟨13,20,0,0,5⟩,⟨13,21,0,0,5⟩,⟨13,22,0,0,5⟩,⟨13,23,0,0,5⟩,⟨13,24,0,0,2⟩,⟨13,26,0,0,8⟩,⟨13,27,0,0,2⟩,⟨14,15,0,0,1⟩,⟨14,16,0,0,1⟩,⟨14,17,0,0,1⟩,⟨14,18,0,0,1⟩,⟨14,19,0,0,1⟩,⟨14,20,0,0,5⟩,⟨14,21,0,0,5⟩,⟨14,22,0,0,5⟩,⟨14,23,0,0,5⟩,⟨14,24,0,0,1⟩,⟨14,26,0,0,1⟩,⟨14,27,0,0,5⟩,⟨15,16,0,0,2⟩,⟨15,17,0,0,1⟩,⟨15,18,0,0,1⟩,⟨15,19,0,0,2⟩,⟨15,20,0,0,6⟩,⟨15,21,0,0,5⟩,⟨15,22,0,0,17⟩,⟨15,23,0,0,6⟩,⟨15,24,0,0,1⟩,⟨15,26,0,0,6⟩,⟨15,27,0,0,2⟩,⟨16,17,0,0,2⟩,⟨16,18,0,0,1⟩,⟨16,19,0,0,1⟩,⟨16,20,0,0,5⟩,⟨16,21,0,0,19⟩,⟨16,22,0,0,7⟩,⟨16,23,0,0,6⟩,⟨16,24,0,0,1⟩,⟨16,26,0,0,6⟩,⟨16,27,0,0,2⟩,⟨17,18,0,0,2⟩,⟨17,19,0,0,1⟩,⟨17,20,0,0,16⟩,⟨17,21,0,0,6⟩,⟨17,22,0,0,6⟩,⟨17,23,0,0,9⟩,⟨17,24,0,0,1⟩,⟨17,26,0,0,1⟩,⟨17,27,0,0,6⟩,⟨18,19,0,0,2⟩,⟨18,20,0,0,8⟩,⟨18,21,0,0,5⟩,⟨18,22,0,0,5⟩,⟨18,23,0,0,8⟩,⟨18,24,0,0,1⟩,⟨18,26,0,0,8⟩,⟨18,27,0,0,5⟩,⟨19,20,0,0,8⟩,⟨19,21,0,0,6⟩,⟨19,22,0,0,6⟩,⟨19,23,0,0,15⟩,⟨19,24,0,0,1⟩,⟨19,26,0,0,1⟩,⟨19,27,0,0,6⟩,⟨20,21,0,0,5⟩,⟨20,22,0,0,5⟩,⟨20,23,0,0,5⟩,⟨20,24,0,0,5⟩,⟨20,26,0,0,15⟩,⟨20,27,0,0,6⟩,⟨21,22,0,0,5⟩,⟨21,23,0,0,5⟩,⟨21,24,0,0,5⟩,⟨21,26,0,0,6⟩,⟨21,27,0,0,17⟩,⟨22,23,0,0,5⟩,⟨22,24,0,0,5⟩,⟨22,26,0,0,6⟩,⟨22,27,0,0,19⟩,⟨23,24,0,0,5⟩,⟨23,26,0,0,16⟩,⟨23,27,0,0,6⟩,⟨24,26,0,0,1⟩,⟨24,27,0,0,2⟩,⟨26,27,0,0,6⟩]
private def rows_12_chunk_0 : List (RejectRow3 50) := [⟨13,14,0,0,5⟩,⟨13,15,0,0,2⟩,⟨13,16,0,0,2⟩,⟨13,17,0,0,2⟩,⟨13,18,0,0,2⟩,⟨13,19,0,0,2⟩,⟨13,20,0,0,5⟩,⟨13,21,0,0,5⟩,⟨13,22,0,0,5⟩,⟨13,23,0,0,5⟩,⟨13,24,0,0,2⟩,⟨13,26,0,0,8⟩,⟨13,27,0,0,2⟩,⟨14,15,0,0,1⟩,⟨14,16,0,0,1⟩,⟨14,17,0,0,1⟩,⟨14,18,0,0,1⟩,⟨14,19,0,0,1⟩,⟨14,20,0,0,5⟩,⟨14,21,0,0,5⟩,⟨14,22,0,0,5⟩,⟨14,23,0,0,5⟩,⟨14,24,0,0,1⟩,⟨14,26,0,0,1⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem all_12_fast_0 : rows_12_chunk_0.all (fastRow3 decode 12) = true := by rfl
private def rows_12_chunk_1 : List (RejectRow3 50) := [⟨14,27,0,0,5⟩,⟨15,16,0,0,2⟩,⟨15,17,0,0,1⟩,⟨15,18,0,0,1⟩,⟨15,19,0,0,2⟩,⟨15,20,0,0,6⟩,⟨15,21,0,0,5⟩,⟨15,22,0,0,17⟩,⟨15,23,0,0,6⟩,⟨15,24,0,0,1⟩,⟨15,26,0,0,6⟩,⟨15,27,0,0,2⟩,⟨16,17,0,0,2⟩,⟨16,18,0,0,1⟩,⟨16,19,0,0,1⟩,⟨16,20,0,0,5⟩,⟨16,21,0,0,19⟩,⟨16,22,0,0,7⟩,⟨16,23,0,0,6⟩,⟨16,24,0,0,1⟩,⟨16,26,0,0,6⟩,⟨16,27,0,0,2⟩,⟨17,18,0,0,2⟩,⟨17,19,0,0,1⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem all_12_fast_1 : rows_12_chunk_1.all (fastRow3 decode 12) = true := by rfl
private def rows_12_chunk_2 : List (RejectRow3 50) := [⟨17,20,0,0,16⟩,⟨17,21,0,0,6⟩,⟨17,22,0,0,6⟩,⟨17,23,0,0,9⟩,⟨17,24,0,0,1⟩,⟨17,26,0,0,1⟩,⟨17,27,0,0,6⟩,⟨18,19,0,0,2⟩,⟨18,20,0,0,8⟩,⟨18,21,0,0,5⟩,⟨18,22,0,0,5⟩,⟨18,23,0,0,8⟩,⟨18,24,0,0,1⟩,⟨18,26,0,0,8⟩,⟨18,27,0,0,5⟩,⟨19,20,0,0,8⟩,⟨19,21,0,0,6⟩,⟨19,22,0,0,6⟩,⟨19,23,0,0,15⟩,⟨19,24,0,0,1⟩,⟨19,26,0,0,1⟩,⟨19,27,0,0,6⟩,⟨20,21,0,0,5⟩,⟨20,22,0,0,5⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem all_12_fast_2 : rows_12_chunk_2.all (fastRow3 decode 12) = true := by rfl
private def rows_12_chunk_3 : List (RejectRow3 50) := [⟨20,23,0,0,5⟩,⟨20,24,0,0,5⟩,⟨20,26,0,0,15⟩,⟨20,27,0,0,6⟩,⟨21,22,0,0,5⟩,⟨21,23,0,0,5⟩,⟨21,24,0,0,5⟩,⟨21,26,0,0,6⟩,⟨21,27,0,0,17⟩,⟨22,23,0,0,5⟩,⟨22,24,0,0,5⟩,⟨22,26,0,0,6⟩,⟨22,27,0,0,19⟩,⟨23,24,0,0,5⟩,⟨23,26,0,0,16⟩,⟨23,27,0,0,6⟩,⟨24,26,0,0,1⟩,⟨24,27,0,0,2⟩,⟨26,27,0,0,6⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem all_12_fast_3 : rows_12_chunk_3.all (fastRow3 decode 12) = true := by rfl
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem all_12 : rows_12.all (checkRow3 decode 12) = true := by
  apply fastRows3_sound
  change (rows_12_chunk_0 ++ rows_12_chunk_1 ++ rows_12_chunk_2 ++ rows_12_chunk_3).all (fastRow3 decode 12) = true
  simp only [List.all_append, all_12_fast_0, all_12_fast_1, all_12_fast_2, all_12_fast_3, Bool.true_and, Bool.and_true]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem keys_12 : rowKeys3 rows_12 = expected3 decode key W 12 :=
  keysFromList3_sound decode key W 12 rows_12 (by rfl)
theorem rejected_12 : ∀ b c : Fin 50, Norm3 decode key 12 b c → (12,b,c) ∉ W → ¬ Covers (SignedK (decode ∘ tuple3 12 b c)) :=
  checkedShard3 decode key W 12 rows_12 all_12 keys_12
end Erdos934.AbelianSix.ProofData.D6_N1_5_10

/- UNCOMPILED. 78 exact stored missing-shift witnesses. -/
namespace Erdos934.AbelianSix.ProofData.D6_N1_5_10
def rows_13 : List (RejectRow3 50) := [⟨14,15,0,0,2⟩,⟨14,16,0,0,2⟩,⟨14,17,0,0,2⟩,⟨14,18,0,0,2⟩,⟨14,19,0,0,2⟩,⟨14,20,0,0,5⟩,⟨14,21,0,0,2⟩,⟨14,22,0,0,5⟩,⟨14,23,0,0,5⟩,⟨14,24,0,0,5⟩,⟨14,26,0,0,6⟩,⟨14,27,0,0,2⟩,⟨15,16,0,0,2⟩,⟨15,17,0,0,1⟩,⟨15,18,0,0,1⟩,⟨15,19,0,0,2⟩,⟨15,20,0,0,9⟩,⟨15,21,0,0,1⟩,⟨15,22,0,0,8⟩,⟨15,23,0,0,18⟩,⟨15,24,0,0,5⟩,⟨15,26,0,0,9⟩,⟨15,27,0,0,2⟩,⟨16,17,0,0,2⟩,⟨16,18,0,0,1⟩,⟨16,19,0,0,1⟩,⟨16,20,0,0,7⟩,⟨16,21,0,0,1⟩,⟨16,22,0,0,15⟩,⟨16,23,0,0,9⟩,⟨16,24,0,0,6⟩,⟨16,26,0,0,1⟩,⟨16,27,0,0,9⟩,⟨17,18,0,0,2⟩,⟨17,19,0,0,1⟩,⟨17,20,0,0,6⟩,⟨17,21,0,0,1⟩,⟨17,22,0,0,6⟩,⟨17,23,0,0,5⟩,⟨17,24,0,0,5⟩,⟨17,26,0,0,6⟩,⟨17,27,0,0,5⟩,⟨18,19,0,0,2⟩,⟨18,20,0,0,19⟩,⟨18,21,0,0,1⟩,⟨18,22,0,0,6⟩,⟨18,23,0,0,7⟩,⟨18,24,0,0,9⟩,⟨18,26,0,0,1⟩,⟨18,27,0,0,9⟩,⟨19,20,0,0,5⟩,⟨19,21,0,0,1⟩,⟨19,22,0,0,9⟩,⟨19,23,0,0,8⟩,⟨19,24,0,0,16⟩,⟨19,26,0,0,9⟩,⟨19,27,0,0,2⟩,⟨20,21,0,0,5⟩,⟨20,22,0,0,5⟩,⟨20,23,0,0,5⟩,⟨20,24,0,0,5⟩,⟨20,26,0,0,15⟩,⟨20,27,0,0,9⟩,⟨21,22,0,0,5⟩,⟨21,23,0,0,5⟩,⟨21,24,0,0,5⟩,⟨21,26,0,0,1⟩,⟨21,27,0,0,2⟩,⟨22,23,0,0,5⟩,⟨22,24,0,0,5⟩,⟨22,26,0,0,19⟩,⟨22,27,0,0,9⟩,⟨23,24,0,0,5⟩,⟨23,26,0,0,9⟩,⟨23,27,0,0,16⟩,⟨24,26,0,0,9⟩,⟨24,27,0,0,18⟩,⟨26,27,0,0,9⟩]
private def rows_13_chunk_0 : List (RejectRow3 50) := [⟨14,15,0,0,2⟩,⟨14,16,0,0,2⟩,⟨14,17,0,0,2⟩,⟨14,18,0,0,2⟩,⟨14,19,0,0,2⟩,⟨14,20,0,0,5⟩,⟨14,21,0,0,2⟩,⟨14,22,0,0,5⟩,⟨14,23,0,0,5⟩,⟨14,24,0,0,5⟩,⟨14,26,0,0,6⟩,⟨14,27,0,0,2⟩,⟨15,16,0,0,2⟩,⟨15,17,0,0,1⟩,⟨15,18,0,0,1⟩,⟨15,19,0,0,2⟩,⟨15,20,0,0,9⟩,⟨15,21,0,0,1⟩,⟨15,22,0,0,8⟩,⟨15,23,0,0,18⟩,⟨15,24,0,0,5⟩,⟨15,26,0,0,9⟩,⟨15,27,0,0,2⟩,⟨16,17,0,0,2⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem all_13_fast_0 : rows_13_chunk_0.all (fastRow3 decode 13) = true := by rfl
private def rows_13_chunk_1 : List (RejectRow3 50) := [⟨16,18,0,0,1⟩,⟨16,19,0,0,1⟩,⟨16,20,0,0,7⟩,⟨16,21,0,0,1⟩,⟨16,22,0,0,15⟩,⟨16,23,0,0,9⟩,⟨16,24,0,0,6⟩,⟨16,26,0,0,1⟩,⟨16,27,0,0,9⟩,⟨17,18,0,0,2⟩,⟨17,19,0,0,1⟩,⟨17,20,0,0,6⟩,⟨17,21,0,0,1⟩,⟨17,22,0,0,6⟩,⟨17,23,0,0,5⟩,⟨17,24,0,0,5⟩,⟨17,26,0,0,6⟩,⟨17,27,0,0,5⟩,⟨18,19,0,0,2⟩,⟨18,20,0,0,19⟩,⟨18,21,0,0,1⟩,⟨18,22,0,0,6⟩,⟨18,23,0,0,7⟩,⟨18,24,0,0,9⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem all_13_fast_1 : rows_13_chunk_1.all (fastRow3 decode 13) = true := by rfl
private def rows_13_chunk_2 : List (RejectRow3 50) := [⟨18,26,0,0,1⟩,⟨18,27,0,0,9⟩,⟨19,20,0,0,5⟩,⟨19,21,0,0,1⟩,⟨19,22,0,0,9⟩,⟨19,23,0,0,8⟩,⟨19,24,0,0,16⟩,⟨19,26,0,0,9⟩,⟨19,27,0,0,2⟩,⟨20,21,0,0,5⟩,⟨20,22,0,0,5⟩,⟨20,23,0,0,5⟩,⟨20,24,0,0,5⟩,⟨20,26,0,0,15⟩,⟨20,27,0,0,9⟩,⟨21,22,0,0,5⟩,⟨21,23,0,0,5⟩,⟨21,24,0,0,5⟩,⟨21,26,0,0,1⟩,⟨21,27,0,0,2⟩,⟨22,23,0,0,5⟩,⟨22,24,0,0,5⟩,⟨22,26,0,0,19⟩,⟨22,27,0,0,9⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem all_13_fast_2 : rows_13_chunk_2.all (fastRow3 decode 13) = true := by rfl
private def rows_13_chunk_3 : List (RejectRow3 50) := [⟨23,24,0,0,5⟩,⟨23,26,0,0,9⟩,⟨23,27,0,0,16⟩,⟨24,26,0,0,9⟩,⟨24,27,0,0,18⟩,⟨26,27,0,0,9⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem all_13_fast_3 : rows_13_chunk_3.all (fastRow3 decode 13) = true := by rfl
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem all_13 : rows_13.all (checkRow3 decode 13) = true := by
  apply fastRows3_sound
  change (rows_13_chunk_0 ++ rows_13_chunk_1 ++ rows_13_chunk_2 ++ rows_13_chunk_3).all (fastRow3 decode 13) = true
  simp only [List.all_append, all_13_fast_0, all_13_fast_1, all_13_fast_2, all_13_fast_3, Bool.true_and, Bool.and_true]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem keys_13 : rowKeys3 rows_13 = expected3 decode key W 13 :=
  keysFromList3_sound decode key W 13 rows_13 (by rfl)
theorem rejected_13 : ∀ b c : Fin 50, Norm3 decode key 13 b c → (13,b,c) ∉ W → ¬ Covers (SignedK (decode ∘ tuple3 13 b c)) :=
  checkedShard3 decode key W 13 rows_13 all_13 keys_13
end Erdos934.AbelianSix.ProofData.D6_N1_5_10

/- UNCOMPILED. 66 exact stored missing-shift witnesses. -/
namespace Erdos934.AbelianSix.ProofData.D6_N1_5_10
def rows_14 : List (RejectRow3 50) := [⟨15,16,0,0,2⟩,⟨15,17,0,0,1⟩,⟨15,18,0,0,1⟩,⟨15,19,0,0,2⟩,⟨15,20,0,0,7⟩,⟨15,21,0,0,7⟩,⟨15,22,0,0,5⟩,⟨15,23,0,0,1⟩,⟨15,24,0,0,19⟩,⟨15,26,0,0,1⟩,⟨15,27,0,0,7⟩,⟨16,17,0,0,2⟩,⟨16,18,0,0,1⟩,⟨16,19,0,0,1⟩,⟨16,20,0,0,6⟩,⟨16,21,0,0,6⟩,⟨16,22,0,0,5⟩,⟨16,23,0,0,1⟩,⟨16,24,0,0,5⟩,⟨16,26,0,0,5⟩,⟨16,27,0,0,6⟩,⟨17,18,0,0,2⟩,⟨17,19,0,0,1⟩,⟨17,20,0,0,5⟩,⟨17,21,0,0,7⟩,⟨17,22,0,0,18⟩,⟨17,23,0,0,1⟩,⟨17,24,0,0,9⟩,⟨17,26,0,0,1⟩,⟨17,27,0,0,7⟩,⟨18,19,0,0,2⟩,⟨18,20,0,0,6⟩,⟨18,21,0,0,15⟩,⟨18,22,0,0,7⟩,⟨18,23,0,0,1⟩,⟨18,24,0,0,7⟩,⟨18,26,0,0,7⟩,⟨18,27,0,0,2⟩,⟨19,20,0,0,17⟩,⟨19,21,0,0,8⟩,⟨19,22,0,0,7⟩,⟨19,23,0,0,1⟩,⟨19,24,0,0,6⟩,⟨19,26,0,0,7⟩,⟨19,27,0,0,2⟩,⟨20,21,0,0,5⟩,⟨20,22,0,0,5⟩,⟨20,23,0,0,5⟩,⟨20,24,0,0,5⟩,⟨20,26,0,0,7⟩,⟨20,27,0,0,15⟩,⟨21,22,0,0,5⟩,⟨21,23,0,0,5⟩,⟨21,24,0,0,5⟩,⟨21,26,0,0,7⟩,⟨21,27,0,0,17⟩,⟨22,23,0,0,5⟩,⟨22,24,0,0,5⟩,⟨22,26,0,0,19⟩,⟨22,27,0,0,7⟩,⟨23,24,0,0,5⟩,⟨23,26,0,0,1⟩,⟨23,27,0,0,2⟩,⟨24,26,0,0,18⟩,⟨24,27,0,0,7⟩,⟨26,27,0,0,7⟩]
private def rows_14_chunk_0 : List (RejectRow3 50) := [⟨15,16,0,0,2⟩,⟨15,17,0,0,1⟩,⟨15,18,0,0,1⟩,⟨15,19,0,0,2⟩,⟨15,20,0,0,7⟩,⟨15,21,0,0,7⟩,⟨15,22,0,0,5⟩,⟨15,23,0,0,1⟩,⟨15,24,0,0,19⟩,⟨15,26,0,0,1⟩,⟨15,27,0,0,7⟩,⟨16,17,0,0,2⟩,⟨16,18,0,0,1⟩,⟨16,19,0,0,1⟩,⟨16,20,0,0,6⟩,⟨16,21,0,0,6⟩,⟨16,22,0,0,5⟩,⟨16,23,0,0,1⟩,⟨16,24,0,0,5⟩,⟨16,26,0,0,5⟩,⟨16,27,0,0,6⟩,⟨17,18,0,0,2⟩,⟨17,19,0,0,1⟩,⟨17,20,0,0,5⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem all_14_fast_0 : rows_14_chunk_0.all (fastRow3 decode 14) = true := by rfl
private def rows_14_chunk_1 : List (RejectRow3 50) := [⟨17,21,0,0,7⟩,⟨17,22,0,0,18⟩,⟨17,23,0,0,1⟩,⟨17,24,0,0,9⟩,⟨17,26,0,0,1⟩,⟨17,27,0,0,7⟩,⟨18,19,0,0,2⟩,⟨18,20,0,0,6⟩,⟨18,21,0,0,15⟩,⟨18,22,0,0,7⟩,⟨18,23,0,0,1⟩,⟨18,24,0,0,7⟩,⟨18,26,0,0,7⟩,⟨18,27,0,0,2⟩,⟨19,20,0,0,17⟩,⟨19,21,0,0,8⟩,⟨19,22,0,0,7⟩,⟨19,23,0,0,1⟩,⟨19,24,0,0,6⟩,⟨19,26,0,0,7⟩,⟨19,27,0,0,2⟩,⟨20,21,0,0,5⟩,⟨20,22,0,0,5⟩,⟨20,23,0,0,5⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem all_14_fast_1 : rows_14_chunk_1.all (fastRow3 decode 14) = true := by rfl
private def rows_14_chunk_2 : List (RejectRow3 50) := [⟨20,24,0,0,5⟩,⟨20,26,0,0,7⟩,⟨20,27,0,0,15⟩,⟨21,22,0,0,5⟩,⟨21,23,0,0,5⟩,⟨21,24,0,0,5⟩,⟨21,26,0,0,7⟩,⟨21,27,0,0,17⟩,⟨22,23,0,0,5⟩,⟨22,24,0,0,5⟩,⟨22,26,0,0,19⟩,⟨22,27,0,0,7⟩,⟨23,24,0,0,5⟩,⟨23,26,0,0,1⟩,⟨23,27,0,0,2⟩,⟨24,26,0,0,18⟩,⟨24,27,0,0,7⟩,⟨26,27,0,0,7⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem all_14_fast_2 : rows_14_chunk_2.all (fastRow3 decode 14) = true := by rfl
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem all_14 : rows_14.all (checkRow3 decode 14) = true := by
  apply fastRows3_sound
  change (rows_14_chunk_0 ++ rows_14_chunk_1 ++ rows_14_chunk_2).all (fastRow3 decode 14) = true
  simp only [List.all_append, all_14_fast_0, all_14_fast_1, all_14_fast_2, Bool.true_and, Bool.and_true]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem keys_14 : rowKeys3 rows_14 = expected3 decode key W 14 :=
  keysFromList3_sound decode key W 14 rows_14 (by rfl)
theorem rejected_14 : ∀ b c : Fin 50, Norm3 decode key 14 b c → (14,b,c) ∉ W → ¬ Covers (SignedK (decode ∘ tuple3 14 b c)) :=
  checkedShard3 decode key W 14 rows_14 all_14 keys_14
end Erdos934.AbelianSix.ProofData.D6_N1_5_10

/- UNCOMPILED. 55 exact stored missing-shift witnesses. -/
namespace Erdos934.AbelianSix.ProofData.D6_N1_5_10
def rows_15 : List (RejectRow3 50) := [⟨16,17,0,0,10⟩,⟨16,18,0,0,10⟩,⟨16,19,0,0,10⟩,⟨16,20,0,0,2⟩,⟨16,21,0,0,11⟩,⟨16,22,0,0,10⟩,⟨16,23,0,0,10⟩,⟨16,24,0,0,2⟩,⟨16,26,0,0,12⟩,⟨16,27,0,0,2⟩,⟨17,18,0,0,10⟩,⟨17,19,0,0,10⟩,⟨17,20,0,0,1⟩,⟨17,21,0,0,10⟩,⟨17,22,0,0,12⟩,⟨17,23,0,0,1⟩,⟨17,24,0,0,10⟩,⟨17,26,0,0,1⟩,⟨17,27,0,0,14⟩,⟨18,19,0,0,10⟩,⟨18,20,0,0,1⟩,⟨18,21,0,0,10⟩,⟨18,22,0,0,1⟩,⟨18,23,0,0,11⟩,⟨18,24,0,0,10⟩,⟨18,26,0,0,1⟩,⟨18,27,0,0,11⟩,⟨19,20,0,0,2⟩,⟨19,21,0,0,2⟩,⟨19,22,0,0,10⟩,⟨19,23,0,0,10⟩,⟨19,24,0,0,13⟩,⟨19,26,0,0,13⟩,⟨19,27,0,0,2⟩,⟨20,21,0,0,2⟩,⟨20,22,0,0,1⟩,⟨20,23,0,0,1⟩,⟨20,24,0,0,2⟩,⟨20,26,0,0,1⟩,⟨20,27,0,0,2⟩,⟨21,22,0,0,10⟩,⟨21,23,0,0,10⟩,⟨21,24,0,0,22⟩,⟨21,26,0,0,16⟩,⟨21,27,0,0,2⟩,⟨22,23,0,0,21⟩,⟨22,24,0,0,10⟩,⟨22,26,0,0,1⟩,⟨22,27,0,0,17⟩,⟨23,24,0,0,10⟩,⟨23,26,0,0,1⟩,⟨23,27,0,0,18⟩,⟨24,26,0,0,19⟩,⟨24,27,0,0,2⟩,⟨26,27,0,0,10⟩]
private def rows_15_chunk_0 : List (RejectRow3 50) := [⟨16,17,0,0,10⟩,⟨16,18,0,0,10⟩,⟨16,19,0,0,10⟩,⟨16,20,0,0,2⟩,⟨16,21,0,0,11⟩,⟨16,22,0,0,10⟩,⟨16,23,0,0,10⟩,⟨16,24,0,0,2⟩,⟨16,26,0,0,12⟩,⟨16,27,0,0,2⟩,⟨17,18,0,0,10⟩,⟨17,19,0,0,10⟩,⟨17,20,0,0,1⟩,⟨17,21,0,0,10⟩,⟨17,22,0,0,12⟩,⟨17,23,0,0,1⟩,⟨17,24,0,0,10⟩,⟨17,26,0,0,1⟩,⟨17,27,0,0,14⟩,⟨18,19,0,0,10⟩,⟨18,20,0,0,1⟩,⟨18,21,0,0,10⟩,⟨18,22,0,0,1⟩,⟨18,23,0,0,11⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem all_15_fast_0 : rows_15_chunk_0.all (fastRow3 decode 15) = true := by rfl
private def rows_15_chunk_1 : List (RejectRow3 50) := [⟨18,24,0,0,10⟩,⟨18,26,0,0,1⟩,⟨18,27,0,0,11⟩,⟨19,20,0,0,2⟩,⟨19,21,0,0,2⟩,⟨19,22,0,0,10⟩,⟨19,23,0,0,10⟩,⟨19,24,0,0,13⟩,⟨19,26,0,0,13⟩,⟨19,27,0,0,2⟩,⟨20,21,0,0,2⟩,⟨20,22,0,0,1⟩,⟨20,23,0,0,1⟩,⟨20,24,0,0,2⟩,⟨20,26,0,0,1⟩,⟨20,27,0,0,2⟩,⟨21,22,0,0,10⟩,⟨21,23,0,0,10⟩,⟨21,24,0,0,22⟩,⟨21,26,0,0,16⟩,⟨21,27,0,0,2⟩,⟨22,23,0,0,21⟩,⟨22,24,0,0,10⟩,⟨22,26,0,0,1⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem all_15_fast_1 : rows_15_chunk_1.all (fastRow3 decode 15) = true := by rfl
private def rows_15_chunk_2 : List (RejectRow3 50) := [⟨22,27,0,0,17⟩,⟨23,24,0,0,10⟩,⟨23,26,0,0,1⟩,⟨23,27,0,0,18⟩,⟨24,26,0,0,19⟩,⟨24,27,0,0,2⟩,⟨26,27,0,0,10⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem all_15_fast_2 : rows_15_chunk_2.all (fastRow3 decode 15) = true := by rfl
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem all_15 : rows_15.all (checkRow3 decode 15) = true := by
  apply fastRows3_sound
  change (rows_15_chunk_0 ++ rows_15_chunk_1 ++ rows_15_chunk_2).all (fastRow3 decode 15) = true
  simp only [List.all_append, all_15_fast_0, all_15_fast_1, all_15_fast_2, Bool.true_and, Bool.and_true]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem keys_15 : rowKeys3 rows_15 = expected3 decode key W 15 :=
  keysFromList3_sound decode key W 15 rows_15 (by rfl)
theorem rejected_15 : ∀ b c : Fin 50, Norm3 decode key 15 b c → (15,b,c) ∉ W → ¬ Covers (SignedK (decode ∘ tuple3 15 b c)) :=
  checkedShard3 decode key W 15 rows_15 all_15 keys_15
end Erdos934.AbelianSix.ProofData.D6_N1_5_10

/- UNCOMPILED. 45 exact stored missing-shift witnesses. -/
namespace Erdos934.AbelianSix.ProofData.D6_N1_5_10
def rows_16 : List (RejectRow3 50) := [⟨17,18,0,0,10⟩,⟨17,19,0,0,10⟩,⟨17,20,0,0,11⟩,⟨17,21,0,0,10⟩,⟨17,22,0,0,2⟩,⟨17,23,0,0,2⟩,⟨17,24,0,0,10⟩,⟨17,26,0,0,11⟩,⟨17,27,0,0,2⟩,⟨18,19,0,0,10⟩,⟨18,20,0,0,11⟩,⟨18,21,0,0,1⟩,⟨18,22,0,0,13⟩,⟨18,23,0,0,1⟩,⟨18,24,0,0,11⟩,⟨18,26,0,0,1⟩,⟨18,27,0,0,13⟩,⟨19,20,0,0,1⟩,⟨19,21,0,0,10⟩,⟨19,22,0,0,12⟩,⟨19,23,0,0,1⟩,⟨19,24,0,0,10⟩,⟨19,26,0,0,1⟩,⟨19,27,0,0,10⟩,⟨20,21,0,0,22⟩,⟨20,22,0,0,14⟩,⟨20,23,0,0,1⟩,⟨20,24,0,0,14⟩,⟨20,26,0,0,1⟩,⟨20,27,0,0,18⟩,⟨21,22,0,0,14⟩,⟨21,23,0,0,1⟩,⟨21,24,0,0,14⟩,⟨21,26,0,0,1⟩,⟨21,27,0,0,19⟩,⟨22,23,0,0,2⟩,⟨22,24,0,0,20⟩,⟨22,26,0,0,15⟩,⟨22,27,0,0,2⟩,⟨23,24,0,0,2⟩,⟨23,26,0,0,1⟩,⟨23,27,0,0,2⟩,⟨24,26,0,0,17⟩,⟨24,27,0,0,2⟩,⟨26,27,0,0,14⟩]
private def rows_16_chunk_0 : List (RejectRow3 50) := [⟨17,18,0,0,10⟩,⟨17,19,0,0,10⟩,⟨17,20,0,0,11⟩,⟨17,21,0,0,10⟩,⟨17,22,0,0,2⟩,⟨17,23,0,0,2⟩,⟨17,24,0,0,10⟩,⟨17,26,0,0,11⟩,⟨17,27,0,0,2⟩,⟨18,19,0,0,10⟩,⟨18,20,0,0,11⟩,⟨18,21,0,0,1⟩,⟨18,22,0,0,13⟩,⟨18,23,0,0,1⟩,⟨18,24,0,0,11⟩,⟨18,26,0,0,1⟩,⟨18,27,0,0,13⟩,⟨19,20,0,0,1⟩,⟨19,21,0,0,10⟩,⟨19,22,0,0,12⟩,⟨19,23,0,0,1⟩,⟨19,24,0,0,10⟩,⟨19,26,0,0,1⟩,⟨19,27,0,0,10⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem all_16_fast_0 : rows_16_chunk_0.all (fastRow3 decode 16) = true := by rfl
private def rows_16_chunk_1 : List (RejectRow3 50) := [⟨20,21,0,0,22⟩,⟨20,22,0,0,14⟩,⟨20,23,0,0,1⟩,⟨20,24,0,0,14⟩,⟨20,26,0,0,1⟩,⟨20,27,0,0,18⟩,⟨21,22,0,0,14⟩,⟨21,23,0,0,1⟩,⟨21,24,0,0,14⟩,⟨21,26,0,0,1⟩,⟨21,27,0,0,19⟩,⟨22,23,0,0,2⟩,⟨22,24,0,0,20⟩,⟨22,26,0,0,15⟩,⟨22,27,0,0,2⟩,⟨23,24,0,0,2⟩,⟨23,26,0,0,1⟩,⟨23,27,0,0,2⟩,⟨24,26,0,0,17⟩,⟨24,27,0,0,2⟩,⟨26,27,0,0,14⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem all_16_fast_1 : rows_16_chunk_1.all (fastRow3 decode 16) = true := by rfl
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem all_16 : rows_16.all (checkRow3 decode 16) = true := by
  apply fastRows3_sound
  change (rows_16_chunk_0 ++ rows_16_chunk_1).all (fastRow3 decode 16) = true
  simp only [List.all_append, all_16_fast_0, all_16_fast_1, Bool.true_and, Bool.and_true]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem keys_16 : rowKeys3 rows_16 = expected3 decode key W 16 :=
  keysFromList3_sound decode key W 16 rows_16 (by rfl)
theorem rejected_16 : ∀ b c : Fin 50, Norm3 decode key 16 b c → (16,b,c) ∉ W → ¬ Covers (SignedK (decode ∘ tuple3 16 b c)) :=
  checkedShard3 decode key W 16 rows_16 all_16 keys_16
end Erdos934.AbelianSix.ProofData.D6_N1_5_10

/- UNCOMPILED. 36 exact stored missing-shift witnesses. -/
namespace Erdos934.AbelianSix.ProofData.D6_N1_5_10
def rows_17 : List (RejectRow3 50) := [⟨18,19,0,0,10⟩,⟨18,20,0,0,2⟩,⟨18,21,0,0,2⟩,⟨18,22,0,0,10⟩,⟨18,23,0,0,10⟩,⟨18,24,0,0,13⟩,⟨18,26,0,0,10⟩,⟨18,27,0,0,2⟩,⟨19,20,0,0,12⟩,⟨19,21,0,0,1⟩,⟨19,22,0,0,10⟩,⟨19,23,0,0,10⟩,⟨19,24,0,0,1⟩,⟨19,26,0,0,1⟩,⟨19,27,0,0,12⟩,⟨20,21,0,0,2⟩,⟨20,22,0,0,23⟩,⟨20,23,0,0,13⟩,⟨20,24,0,0,13⟩,⟨20,26,0,0,16⟩,⟨20,27,0,0,2⟩,⟨21,22,0,0,2⟩,⟨21,23,0,0,1⟩,⟨21,24,0,0,1⟩,⟨21,26,0,0,1⟩,⟨21,27,0,0,2⟩,⟨22,23,0,0,13⟩,⟨22,24,0,0,13⟩,⟨22,26,0,0,18⟩,⟨22,27,0,0,2⟩,⟨23,24,0,0,20⟩,⟨23,26,0,0,1⟩,⟨23,27,0,0,19⟩,⟨24,26,0,0,1⟩,⟨24,27,0,0,15⟩,⟨26,27,0,0,13⟩]
private def rows_17_chunk_0 : List (RejectRow3 50) := [⟨18,19,0,0,10⟩,⟨18,20,0,0,2⟩,⟨18,21,0,0,2⟩,⟨18,22,0,0,10⟩,⟨18,23,0,0,10⟩,⟨18,24,0,0,13⟩,⟨18,26,0,0,10⟩,⟨18,27,0,0,2⟩,⟨19,20,0,0,12⟩,⟨19,21,0,0,1⟩,⟨19,22,0,0,10⟩,⟨19,23,0,0,10⟩,⟨19,24,0,0,1⟩,⟨19,26,0,0,1⟩,⟨19,27,0,0,12⟩,⟨20,21,0,0,2⟩,⟨20,22,0,0,23⟩,⟨20,23,0,0,13⟩,⟨20,24,0,0,13⟩,⟨20,26,0,0,16⟩,⟨20,27,0,0,2⟩,⟨21,22,0,0,2⟩,⟨21,23,0,0,1⟩,⟨21,24,0,0,1⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem all_17_fast_0 : rows_17_chunk_0.all (fastRow3 decode 17) = true := by rfl
private def rows_17_chunk_1 : List (RejectRow3 50) := [⟨21,26,0,0,1⟩,⟨21,27,0,0,2⟩,⟨22,23,0,0,13⟩,⟨22,24,0,0,13⟩,⟨22,26,0,0,18⟩,⟨22,27,0,0,2⟩,⟨23,24,0,0,20⟩,⟨23,26,0,0,1⟩,⟨23,27,0,0,19⟩,⟨24,26,0,0,1⟩,⟨24,27,0,0,15⟩,⟨26,27,0,0,13⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem all_17_fast_1 : rows_17_chunk_1.all (fastRow3 decode 17) = true := by rfl
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem all_17 : rows_17.all (checkRow3 decode 17) = true := by
  apply fastRows3_sound
  change (rows_17_chunk_0 ++ rows_17_chunk_1).all (fastRow3 decode 17) = true
  simp only [List.all_append, all_17_fast_0, all_17_fast_1, Bool.true_and, Bool.and_true]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem keys_17 : rowKeys3 rows_17 = expected3 decode key W 17 :=
  keysFromList3_sound decode key W 17 rows_17 (by rfl)
theorem rejected_17 : ∀ b c : Fin 50, Norm3 decode key 17 b c → (17,b,c) ∉ W → ¬ Covers (SignedK (decode ∘ tuple3 17 b c)) :=
  checkedShard3 decode key W 17 rows_17 all_17 keys_17
end Erdos934.AbelianSix.ProofData.D6_N1_5_10

/- UNCOMPILED. 28 exact stored missing-shift witnesses. -/
namespace Erdos934.AbelianSix.ProofData.D6_N1_5_10
def rows_18 : List (RejectRow3 50) := [⟨19,20,0,0,13⟩,⟨19,21,0,0,12⟩,⟨19,22,0,0,12⟩,⟨19,23,0,0,2⟩,⟨19,24,0,0,2⟩,⟨19,26,0,0,14⟩,⟨19,27,0,0,2⟩,⟨20,21,0,0,12⟩,⟨20,22,0,0,12⟩,⟨20,23,0,0,21⟩,⟨20,24,0,0,2⟩,⟨20,26,0,0,19⟩,⟨20,27,0,0,2⟩,⟨21,22,0,0,20⟩,⟨21,23,0,0,12⟩,⟨21,24,0,0,1⟩,⟨21,26,0,0,1⟩,⟨21,27,0,0,15⟩,⟨22,23,0,0,12⟩,⟨22,24,0,0,1⟩,⟨22,26,0,0,1⟩,⟨22,27,0,0,16⟩,⟨23,24,0,0,2⟩,⟨23,26,0,0,17⟩,⟨23,27,0,0,2⟩,⟨24,26,0,0,1⟩,⟨24,27,0,0,2⟩,⟨26,27,0,0,12⟩]
private def rows_18_chunk_0 : List (RejectRow3 50) := [⟨19,20,0,0,13⟩,⟨19,21,0,0,12⟩,⟨19,22,0,0,12⟩,⟨19,23,0,0,2⟩,⟨19,24,0,0,2⟩,⟨19,26,0,0,14⟩,⟨19,27,0,0,2⟩,⟨20,21,0,0,12⟩,⟨20,22,0,0,12⟩,⟨20,23,0,0,21⟩,⟨20,24,0,0,2⟩,⟨20,26,0,0,19⟩,⟨20,27,0,0,2⟩,⟨21,22,0,0,20⟩,⟨21,23,0,0,12⟩,⟨21,24,0,0,1⟩,⟨21,26,0,0,1⟩,⟨21,27,0,0,15⟩,⟨22,23,0,0,12⟩,⟨22,24,0,0,1⟩,⟨22,26,0,0,1⟩,⟨22,27,0,0,16⟩,⟨23,24,0,0,2⟩,⟨23,26,0,0,17⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem all_18_fast_0 : rows_18_chunk_0.all (fastRow3 decode 18) = true := by rfl
private def rows_18_chunk_1 : List (RejectRow3 50) := [⟨23,27,0,0,2⟩,⟨24,26,0,0,1⟩,⟨24,27,0,0,2⟩,⟨26,27,0,0,12⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem all_18_fast_1 : rows_18_chunk_1.all (fastRow3 decode 18) = true := by rfl
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem all_18 : rows_18.all (checkRow3 decode 18) = true := by
  apply fastRows3_sound
  change (rows_18_chunk_0 ++ rows_18_chunk_1).all (fastRow3 decode 18) = true
  simp only [List.all_append, all_18_fast_0, all_18_fast_1, Bool.true_and, Bool.and_true]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem keys_18 : rowKeys3 rows_18 = expected3 decode key W 18 :=
  keysFromList3_sound decode key W 18 rows_18 (by rfl)
theorem rejected_18 : ∀ b c : Fin 50, Norm3 decode key 18 b c → (18,b,c) ∉ W → ¬ Covers (SignedK (decode ∘ tuple3 18 b c)) :=
  checkedShard3 decode key W 18 rows_18 all_18 keys_18
end Erdos934.AbelianSix.ProofData.D6_N1_5_10

