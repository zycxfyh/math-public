import KeyList
import Erdos934Cert.D6_N1_7_7_Base
/- UNCOMPILED. 91 exact stored missing-shift witnesses. -/
namespace Erdos934.AbelianSix.ProofData.D6_N1_7_7
def rows_13 : List (RejectRow3 49) := [⟨14,15,0,0,10⟩,⟨14,16,0,0,1⟩,⟨14,17,0,0,1⟩,⟨14,18,0,0,7⟩,⟨14,19,0,0,1⟩,⟨14,20,0,0,3⟩,⟨14,21,0,0,3⟩,⟨14,22,0,0,3⟩,⟨14,23,0,0,1⟩,⟨14,24,0,0,1⟩,⟨14,25,0,0,1⟩,⟨14,26,0,0,3⟩,⟨14,27,0,0,1⟩,⟨15,16,0,0,2⟩,⟨15,17,0,0,1⟩,⟨15,18,0,0,2⟩,⟨15,19,0,0,1⟩,⟨15,20,0,0,10⟩,⟨15,21,0,0,2⟩,⟨15,22,0,0,2⟩,⟨15,23,0,0,1⟩,⟨15,24,0,0,1⟩,⟨15,25,0,0,1⟩,⟨15,26,0,0,1⟩,⟨15,27,0,0,2⟩,⟨16,17,0,0,8⟩,⟨16,18,0,0,7⟩,⟨16,19,0,0,1⟩,⟨16,20,0,0,2⟩,⟨16,21,0,0,2⟩,⟨16,22,0,0,2⟩,⟨16,23,0,0,2⟩,⟨16,24,0,0,1⟩,⟨16,25,0,0,1⟩,⟨16,26,0,0,1⟩,⟨16,27,0,0,1⟩,⟨17,18,0,0,3⟩,⟨17,19,0,0,1⟩,⟨17,20,0,0,8⟩,⟨17,21,0,0,3⟩,⟨17,22,0,0,3⟩,⟨17,23,0,0,1⟩,⟨17,24,0,0,3⟩,⟨17,25,0,0,1⟩,⟨17,26,0,0,1⟩,⟨17,27,0,0,1⟩,⟨18,19,0,0,2⟩,⟨18,20,0,0,3⟩,⟨18,21,0,0,2⟩,⟨18,22,0,0,3⟩,⟨18,23,0,0,2⟩,⟨18,24,0,0,3⟩,⟨18,25,0,0,2⟩,⟨18,26,0,0,3⟩,⟨18,27,0,0,2⟩,⟨19,20,0,0,2⟩,⟨19,21,0,0,2⟩,⟨19,22,0,0,2⟩,⟨19,23,0,0,1⟩,⟨19,24,0,0,3⟩,⟨19,25,0,0,1⟩,⟨19,26,0,0,3⟩,⟨19,27,0,0,1⟩,⟨20,21,0,0,3⟩,⟨20,22,0,0,2⟩,⟨20,23,0,0,2⟩,⟨20,24,0,0,3⟩,⟨20,25,0,0,2⟩,⟨20,26,0,0,3⟩,⟨20,27,0,0,2⟩,⟨21,22,0,0,2⟩,⟨21,23,0,0,24⟩,⟨21,24,0,0,23⟩,⟨21,25,0,0,2⟩,⟨21,26,0,0,10⟩,⟨21,27,0,0,10⟩,⟨22,23,0,0,8⟩,⟨22,24,0,0,7⟩,⟨22,25,0,0,2⟩,⟨22,26,0,0,23⟩,⟨22,27,0,0,24⟩,⟨23,24,0,0,21⟩,⟨23,25,0,0,1⟩,⟨23,26,0,0,8⟩,⟨23,27,0,0,1⟩,⟨24,25,0,0,3⟩,⟨24,26,0,0,1⟩,⟨24,27,0,0,7⟩,⟨25,26,0,0,3⟩,⟨25,27,0,0,1⟩,⟨26,27,0,0,21⟩]
private def rows_13_chunk_0 : List (RejectRow3 49) := [⟨14,15,0,0,10⟩,⟨14,16,0,0,1⟩,⟨14,17,0,0,1⟩,⟨14,18,0,0,7⟩,⟨14,19,0,0,1⟩,⟨14,20,0,0,3⟩,⟨14,21,0,0,3⟩,⟨14,22,0,0,3⟩,⟨14,23,0,0,1⟩,⟨14,24,0,0,1⟩,⟨14,25,0,0,1⟩,⟨14,26,0,0,3⟩,⟨14,27,0,0,1⟩,⟨15,16,0,0,2⟩,⟨15,17,0,0,1⟩,⟨15,18,0,0,2⟩,⟨15,19,0,0,1⟩,⟨15,20,0,0,10⟩,⟨15,21,0,0,2⟩,⟨15,22,0,0,2⟩,⟨15,23,0,0,1⟩,⟨15,24,0,0,1⟩,⟨15,25,0,0,1⟩,⟨15,26,0,0,1⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem all_13_fast_0 : rows_13_chunk_0.all (fastRow3 decode 13) = true := by rfl
private def rows_13_chunk_1 : List (RejectRow3 49) := [⟨15,27,0,0,2⟩,⟨16,17,0,0,8⟩,⟨16,18,0,0,7⟩,⟨16,19,0,0,1⟩,⟨16,20,0,0,2⟩,⟨16,21,0,0,2⟩,⟨16,22,0,0,2⟩,⟨16,23,0,0,2⟩,⟨16,24,0,0,1⟩,⟨16,25,0,0,1⟩,⟨16,26,0,0,1⟩,⟨16,27,0,0,1⟩,⟨17,18,0,0,3⟩,⟨17,19,0,0,1⟩,⟨17,20,0,0,8⟩,⟨17,21,0,0,3⟩,⟨17,22,0,0,3⟩,⟨17,23,0,0,1⟩,⟨17,24,0,0,3⟩,⟨17,25,0,0,1⟩,⟨17,26,0,0,1⟩,⟨17,27,0,0,1⟩,⟨18,19,0,0,2⟩,⟨18,20,0,0,3⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem all_13_fast_1 : rows_13_chunk_1.all (fastRow3 decode 13) = true := by rfl
private def rows_13_chunk_2 : List (RejectRow3 49) := [⟨18,21,0,0,2⟩,⟨18,22,0,0,3⟩,⟨18,23,0,0,2⟩,⟨18,24,0,0,3⟩,⟨18,25,0,0,2⟩,⟨18,26,0,0,3⟩,⟨18,27,0,0,2⟩,⟨19,20,0,0,2⟩,⟨19,21,0,0,2⟩,⟨19,22,0,0,2⟩,⟨19,23,0,0,1⟩,⟨19,24,0,0,3⟩,⟨19,25,0,0,1⟩,⟨19,26,0,0,3⟩,⟨19,27,0,0,1⟩,⟨20,21,0,0,3⟩,⟨20,22,0,0,2⟩,⟨20,23,0,0,2⟩,⟨20,24,0,0,3⟩,⟨20,25,0,0,2⟩,⟨20,26,0,0,3⟩,⟨20,27,0,0,2⟩,⟨21,22,0,0,2⟩,⟨21,23,0,0,24⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem all_13_fast_2 : rows_13_chunk_2.all (fastRow3 decode 13) = true := by rfl
private def rows_13_chunk_3 : List (RejectRow3 49) := [⟨21,24,0,0,23⟩,⟨21,25,0,0,2⟩,⟨21,26,0,0,10⟩,⟨21,27,0,0,10⟩,⟨22,23,0,0,8⟩,⟨22,24,0,0,7⟩,⟨22,25,0,0,2⟩,⟨22,26,0,0,23⟩,⟨22,27,0,0,24⟩,⟨23,24,0,0,21⟩,⟨23,25,0,0,1⟩,⟨23,26,0,0,8⟩,⟨23,27,0,0,1⟩,⟨24,25,0,0,3⟩,⟨24,26,0,0,1⟩,⟨24,27,0,0,7⟩,⟨25,26,0,0,3⟩,⟨25,27,0,0,1⟩,⟨26,27,0,0,21⟩]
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
theorem rejected_13 : ∀ b c : Fin 49, Norm3 decode key 13 b c → (13,b,c) ∉ W → ¬ Covers (SignedK (decode ∘ tuple3 13 b c)) :=
  checkedShard3 decode key W 13 rows_13 all_13 keys_13
end Erdos934.AbelianSix.ProofData.D6_N1_7_7

/- UNCOMPILED. 78 exact stored missing-shift witnesses. -/
namespace Erdos934.AbelianSix.ProofData.D6_N1_7_7
def rows_14 : List (RejectRow3 49) := [⟨15,16,0,0,3⟩,⟨15,17,0,0,9⟩,⟨15,18,0,0,2⟩,⟨15,19,0,0,10⟩,⟨15,20,0,0,3⟩,⟨15,21,0,0,2⟩,⟨15,22,0,0,3⟩,⟨15,23,0,0,17⟩,⟨15,24,0,0,2⟩,⟨15,25,0,0,9⟩,⟨15,26,0,0,3⟩,⟨15,27,0,0,2⟩,⟨16,17,0,0,13⟩,⟨16,18,0,0,1⟩,⟨16,19,0,0,1⟩,⟨16,20,0,0,11⟩,⟨16,21,0,0,1⟩,⟨16,22,0,0,11⟩,⟨16,23,0,0,1⟩,⟨16,24,0,0,1⟩,⟨16,25,0,0,20⟩,⟨16,26,0,0,1⟩,⟨16,27,0,0,3⟩,⟨17,18,0,0,2⟩,⟨17,19,0,0,1⟩,⟨17,20,0,0,2⟩,⟨17,21,0,0,1⟩,⟨17,22,0,0,2⟩,⟨17,23,0,0,1⟩,⟨17,24,0,0,2⟩,⟨17,25,0,0,1⟩,⟨17,26,0,0,13⟩,⟨17,27,0,0,16⟩,⟨18,19,0,0,8⟩,⟨18,20,0,0,12⟩,⟨18,21,0,0,1⟩,⟨18,22,0,0,19⟩,⟨18,23,0,0,8⟩,⟨18,24,0,0,1⟩,⟨18,25,0,0,2⟩,⟨18,26,0,0,1⟩,⟨18,27,0,0,2⟩,⟨19,20,0,0,3⟩,⟨19,21,0,0,1⟩,⟨19,22,0,0,3⟩,⟨19,23,0,0,1⟩,⟨19,24,0,0,15⟩,⟨19,25,0,0,1⟩,⟨19,26,0,0,1⟩,⟨19,27,0,0,10⟩,⟨20,21,0,0,2⟩,⟨20,22,0,0,2⟩,⟨20,23,0,0,3⟩,⟨20,24,0,0,12⟩,⟨20,25,0,0,2⟩,⟨20,26,0,0,18⟩,⟨20,27,0,0,3⟩,⟨21,22,0,0,2⟩,⟨21,23,0,0,1⟩,⟨21,24,0,0,1⟩,⟨21,25,0,0,1⟩,⟨21,26,0,0,1⟩,⟨21,27,0,0,2⟩,⟨22,23,0,0,3⟩,⟨22,24,0,0,15⟩,⟨22,25,0,0,2⟩,⟨22,26,0,0,15⟩,⟨22,27,0,0,3⟩,⟨23,24,0,0,16⟩,⟨23,25,0,0,1⟩,⟨23,26,0,0,1⟩,⟨23,27,0,0,16⟩,⟨24,25,0,0,2⟩,⟨24,26,0,0,1⟩,⟨24,27,0,0,2⟩,⟨25,26,0,0,18⟩,⟨25,27,0,0,18⟩,⟨26,27,0,0,3⟩]
private def rows_14_chunk_0 : List (RejectRow3 49) := [⟨15,16,0,0,3⟩,⟨15,17,0,0,9⟩,⟨15,18,0,0,2⟩,⟨15,19,0,0,10⟩,⟨15,20,0,0,3⟩,⟨15,21,0,0,2⟩,⟨15,22,0,0,3⟩,⟨15,23,0,0,17⟩,⟨15,24,0,0,2⟩,⟨15,25,0,0,9⟩,⟨15,26,0,0,3⟩,⟨15,27,0,0,2⟩,⟨16,17,0,0,13⟩,⟨16,18,0,0,1⟩,⟨16,19,0,0,1⟩,⟨16,20,0,0,11⟩,⟨16,21,0,0,1⟩,⟨16,22,0,0,11⟩,⟨16,23,0,0,1⟩,⟨16,24,0,0,1⟩,⟨16,25,0,0,20⟩,⟨16,26,0,0,1⟩,⟨16,27,0,0,3⟩,⟨17,18,0,0,2⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem all_14_fast_0 : rows_14_chunk_0.all (fastRow3 decode 14) = true := by rfl
private def rows_14_chunk_1 : List (RejectRow3 49) := [⟨17,19,0,0,1⟩,⟨17,20,0,0,2⟩,⟨17,21,0,0,1⟩,⟨17,22,0,0,2⟩,⟨17,23,0,0,1⟩,⟨17,24,0,0,2⟩,⟨17,25,0,0,1⟩,⟨17,26,0,0,13⟩,⟨17,27,0,0,16⟩,⟨18,19,0,0,8⟩,⟨18,20,0,0,12⟩,⟨18,21,0,0,1⟩,⟨18,22,0,0,19⟩,⟨18,23,0,0,8⟩,⟨18,24,0,0,1⟩,⟨18,25,0,0,2⟩,⟨18,26,0,0,1⟩,⟨18,27,0,0,2⟩,⟨19,20,0,0,3⟩,⟨19,21,0,0,1⟩,⟨19,22,0,0,3⟩,⟨19,23,0,0,1⟩,⟨19,24,0,0,15⟩,⟨19,25,0,0,1⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem all_14_fast_1 : rows_14_chunk_1.all (fastRow3 decode 14) = true := by rfl
private def rows_14_chunk_2 : List (RejectRow3 49) := [⟨19,26,0,0,1⟩,⟨19,27,0,0,10⟩,⟨20,21,0,0,2⟩,⟨20,22,0,0,2⟩,⟨20,23,0,0,3⟩,⟨20,24,0,0,12⟩,⟨20,25,0,0,2⟩,⟨20,26,0,0,18⟩,⟨20,27,0,0,3⟩,⟨21,22,0,0,2⟩,⟨21,23,0,0,1⟩,⟨21,24,0,0,1⟩,⟨21,25,0,0,1⟩,⟨21,26,0,0,1⟩,⟨21,27,0,0,2⟩,⟨22,23,0,0,3⟩,⟨22,24,0,0,15⟩,⟨22,25,0,0,2⟩,⟨22,26,0,0,15⟩,⟨22,27,0,0,3⟩,⟨23,24,0,0,16⟩,⟨23,25,0,0,1⟩,⟨23,26,0,0,1⟩,⟨23,27,0,0,16⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem all_14_fast_2 : rows_14_chunk_2.all (fastRow3 decode 14) = true := by rfl
private def rows_14_chunk_3 : List (RejectRow3 49) := [⟨24,25,0,0,2⟩,⟨24,26,0,0,1⟩,⟨24,27,0,0,2⟩,⟨25,26,0,0,18⟩,⟨25,27,0,0,18⟩,⟨26,27,0,0,3⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem all_14_fast_3 : rows_14_chunk_3.all (fastRow3 decode 14) = true := by rfl
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem all_14 : rows_14.all (checkRow3 decode 14) = true := by
  apply fastRows3_sound
  change (rows_14_chunk_0 ++ rows_14_chunk_1 ++ rows_14_chunk_2 ++ rows_14_chunk_3).all (fastRow3 decode 14) = true
  simp only [List.all_append, all_14_fast_0, all_14_fast_1, all_14_fast_2, all_14_fast_3, Bool.true_and, Bool.and_true]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem keys_14 : rowKeys3 rows_14 = expected3 decode key W 14 :=
  keysFromList3_sound decode key W 14 rows_14 (by rfl)
theorem rejected_14 : ∀ b c : Fin 49, Norm3 decode key 14 b c → (14,b,c) ∉ W → ¬ Covers (SignedK (decode ∘ tuple3 14 b c)) :=
  checkedShard3 decode key W 14 rows_14 all_14 keys_14
end Erdos934.AbelianSix.ProofData.D6_N1_7_7

/- UNCOMPILED. 66 exact stored missing-shift witnesses. -/
namespace Erdos934.AbelianSix.ProofData.D6_N1_7_7
def rows_15 : List (RejectRow3 49) := [⟨16,17,0,0,3⟩,⟨16,18,0,0,13⟩,⟨16,19,0,0,2⟩,⟨16,20,0,0,7⟩,⟨16,21,0,0,18⟩,⟨16,22,0,0,2⟩,⟨16,23,0,0,13⟩,⟨16,24,0,0,3⟩,⟨16,25,0,0,2⟩,⟨16,26,0,0,2⟩,⟨16,27,0,0,3⟩,⟨17,18,0,0,10⟩,⟨17,19,0,0,1⟩,⟨17,20,0,0,1⟩,⟨17,21,0,0,1⟩,⟨17,22,0,0,1⟩,⟨17,23,0,0,14⟩,⟨17,24,0,0,1⟩,⟨17,25,0,0,3⟩,⟨17,26,0,0,1⟩,⟨17,27,0,0,8⟩,⟨18,19,0,0,2⟩,⟨18,20,0,0,1⟩,⟨18,21,0,0,1⟩,⟨18,22,0,0,2⟩,⟨18,23,0,0,1⟩,⟨18,24,0,0,10⟩,⟨18,25,0,0,17⟩,⟨18,26,0,0,1⟩,⟨18,27,0,0,2⟩,⟨19,20,0,0,12⟩,⟨19,21,0,0,12⟩,⟨19,22,0,0,1⟩,⟨19,23,0,0,2⟩,⟨19,24,0,0,1⟩,⟨19,25,0,0,2⟩,⟨19,26,0,0,1⟩,⟨19,27,0,0,20⟩,⟨20,21,0,0,1⟩,⟨20,22,0,0,16⟩,⟨20,23,0,0,1⟩,⟨20,24,0,0,1⟩,⟨20,25,0,0,7⟩,⟨20,26,0,0,1⟩,⟨20,27,0,0,3⟩,⟨21,22,0,0,17⟩,⟨21,23,0,0,1⟩,⟨21,24,0,0,1⟩,⟨21,25,0,0,14⟩,⟨21,26,0,0,1⟩,⟨21,27,0,0,3⟩,⟨22,23,0,0,2⟩,⟨22,24,0,0,1⟩,⟨22,25,0,0,2⟩,⟨22,26,0,0,1⟩,⟨22,27,0,0,16⟩,⟨23,24,0,0,19⟩,⟨23,25,0,0,14⟩,⟨23,26,0,0,1⟩,⟨23,27,0,0,2⟩,⟨24,25,0,0,3⟩,⟨24,26,0,0,1⟩,⟨24,27,0,0,16⟩,⟨25,26,0,0,2⟩,⟨25,27,0,0,3⟩,⟨26,27,0,0,2⟩]
private def rows_15_chunk_0 : List (RejectRow3 49) := [⟨16,17,0,0,3⟩,⟨16,18,0,0,13⟩,⟨16,19,0,0,2⟩,⟨16,20,0,0,7⟩,⟨16,21,0,0,18⟩,⟨16,22,0,0,2⟩,⟨16,23,0,0,13⟩,⟨16,24,0,0,3⟩,⟨16,25,0,0,2⟩,⟨16,26,0,0,2⟩,⟨16,27,0,0,3⟩,⟨17,18,0,0,10⟩,⟨17,19,0,0,1⟩,⟨17,20,0,0,1⟩,⟨17,21,0,0,1⟩,⟨17,22,0,0,1⟩,⟨17,23,0,0,14⟩,⟨17,24,0,0,1⟩,⟨17,25,0,0,3⟩,⟨17,26,0,0,1⟩,⟨17,27,0,0,8⟩,⟨18,19,0,0,2⟩,⟨18,20,0,0,1⟩,⟨18,21,0,0,1⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem all_15_fast_0 : rows_15_chunk_0.all (fastRow3 decode 15) = true := by rfl
private def rows_15_chunk_1 : List (RejectRow3 49) := [⟨18,22,0,0,2⟩,⟨18,23,0,0,1⟩,⟨18,24,0,0,10⟩,⟨18,25,0,0,17⟩,⟨18,26,0,0,1⟩,⟨18,27,0,0,2⟩,⟨19,20,0,0,12⟩,⟨19,21,0,0,12⟩,⟨19,22,0,0,1⟩,⟨19,23,0,0,2⟩,⟨19,24,0,0,1⟩,⟨19,25,0,0,2⟩,⟨19,26,0,0,1⟩,⟨19,27,0,0,20⟩,⟨20,21,0,0,1⟩,⟨20,22,0,0,16⟩,⟨20,23,0,0,1⟩,⟨20,24,0,0,1⟩,⟨20,25,0,0,7⟩,⟨20,26,0,0,1⟩,⟨20,27,0,0,3⟩,⟨21,22,0,0,17⟩,⟨21,23,0,0,1⟩,⟨21,24,0,0,1⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem all_15_fast_1 : rows_15_chunk_1.all (fastRow3 decode 15) = true := by rfl
private def rows_15_chunk_2 : List (RejectRow3 49) := [⟨21,25,0,0,14⟩,⟨21,26,0,0,1⟩,⟨21,27,0,0,3⟩,⟨22,23,0,0,2⟩,⟨22,24,0,0,1⟩,⟨22,25,0,0,2⟩,⟨22,26,0,0,1⟩,⟨22,27,0,0,16⟩,⟨23,24,0,0,19⟩,⟨23,25,0,0,14⟩,⟨23,26,0,0,1⟩,⟨23,27,0,0,2⟩,⟨24,25,0,0,3⟩,⟨24,26,0,0,1⟩,⟨24,27,0,0,16⟩,⟨25,26,0,0,2⟩,⟨25,27,0,0,3⟩,⟨26,27,0,0,2⟩]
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
theorem rejected_15 : ∀ b c : Fin 49, Norm3 decode key 15 b c → (15,b,c) ∉ W → ¬ Covers (SignedK (decode ∘ tuple3 15 b c)) :=
  checkedShard3 decode key W 15 rows_15 all_15 keys_15
end Erdos934.AbelianSix.ProofData.D6_N1_7_7

/- UNCOMPILED. 55 exact stored missing-shift witnesses. -/
namespace Erdos934.AbelianSix.ProofData.D6_N1_7_7
def rows_16 : List (RejectRow3 49) := [⟨17,18,0,0,3⟩,⟨17,19,0,0,10⟩,⟨17,20,0,0,2⟩,⟨17,21,0,0,10⟩,⟨17,22,0,0,3⟩,⟨17,23,0,0,2⟩,⟨17,24,0,0,2⟩,⟨17,25,0,0,3⟩,⟨17,26,0,0,19⟩,⟨17,27,0,0,2⟩,⟨18,19,0,0,7⟩,⟨18,20,0,0,1⟩,⟨18,21,0,0,15⟩,⟨18,22,0,0,1⟩,⟨18,23,0,0,3⟩,⟨18,24,0,0,1⟩,⟨18,25,0,0,12⟩,⟨18,26,0,0,1⟩,⟨18,27,0,0,1⟩,⟨19,20,0,0,2⟩,⟨19,21,0,0,1⟩,⟨19,22,0,0,7⟩,⟨19,23,0,0,18⟩,⟨19,24,0,0,1⟩,⟨19,25,0,0,2⟩,⟨19,26,0,0,1⟩,⟨19,27,0,0,2⟩,⟨20,21,0,0,2⟩,⟨20,22,0,0,1⟩,⟨20,23,0,0,2⟩,⟨20,24,0,0,1⟩,⟨20,25,0,0,14⟩,⟨20,26,0,0,9⟩,⟨20,27,0,0,1⟩,⟨21,22,0,0,14⟩,⟨21,23,0,0,15⟩,⟨21,24,0,0,1⟩,⟨21,25,0,0,2⟩,⟨21,26,0,0,1⟩,⟨21,27,0,0,2⟩,⟨22,23,0,0,3⟩,⟨22,24,0,0,1⟩,⟨22,25,0,0,14⟩,⟨22,26,0,0,1⟩,⟨22,27,0,0,1⟩,⟨23,24,0,0,2⟩,⟨23,25,0,0,3⟩,⟨23,26,0,0,15⟩,⟨23,27,0,0,2⟩,⟨24,25,0,0,2⟩,⟨24,26,0,0,1⟩,⟨24,27,0,0,1⟩,⟨25,26,0,0,3⟩,⟨25,27,0,0,17⟩,⟨26,27,0,0,18⟩]
private def rows_16_chunk_0 : List (RejectRow3 49) := [⟨17,18,0,0,3⟩,⟨17,19,0,0,10⟩,⟨17,20,0,0,2⟩,⟨17,21,0,0,10⟩,⟨17,22,0,0,3⟩,⟨17,23,0,0,2⟩,⟨17,24,0,0,2⟩,⟨17,25,0,0,3⟩,⟨17,26,0,0,19⟩,⟨17,27,0,0,2⟩,⟨18,19,0,0,7⟩,⟨18,20,0,0,1⟩,⟨18,21,0,0,15⟩,⟨18,22,0,0,1⟩,⟨18,23,0,0,3⟩,⟨18,24,0,0,1⟩,⟨18,25,0,0,12⟩,⟨18,26,0,0,1⟩,⟨18,27,0,0,1⟩,⟨19,20,0,0,2⟩,⟨19,21,0,0,1⟩,⟨19,22,0,0,7⟩,⟨19,23,0,0,18⟩,⟨19,24,0,0,1⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem all_16_fast_0 : rows_16_chunk_0.all (fastRow3 decode 16) = true := by rfl
private def rows_16_chunk_1 : List (RejectRow3 49) := [⟨19,25,0,0,2⟩,⟨19,26,0,0,1⟩,⟨19,27,0,0,2⟩,⟨20,21,0,0,2⟩,⟨20,22,0,0,1⟩,⟨20,23,0,0,2⟩,⟨20,24,0,0,1⟩,⟨20,25,0,0,14⟩,⟨20,26,0,0,9⟩,⟨20,27,0,0,1⟩,⟨21,22,0,0,14⟩,⟨21,23,0,0,15⟩,⟨21,24,0,0,1⟩,⟨21,25,0,0,2⟩,⟨21,26,0,0,1⟩,⟨21,27,0,0,2⟩,⟨22,23,0,0,3⟩,⟨22,24,0,0,1⟩,⟨22,25,0,0,14⟩,⟨22,26,0,0,1⟩,⟨22,27,0,0,1⟩,⟨23,24,0,0,2⟩,⟨23,25,0,0,3⟩,⟨23,26,0,0,15⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem all_16_fast_1 : rows_16_chunk_1.all (fastRow3 decode 16) = true := by rfl
private def rows_16_chunk_2 : List (RejectRow3 49) := [⟨23,27,0,0,2⟩,⟨24,25,0,0,2⟩,⟨24,26,0,0,1⟩,⟨24,27,0,0,1⟩,⟨25,26,0,0,3⟩,⟨25,27,0,0,17⟩,⟨26,27,0,0,18⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem all_16_fast_2 : rows_16_chunk_2.all (fastRow3 decode 16) = true := by rfl
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem all_16 : rows_16.all (checkRow3 decode 16) = true := by
  apply fastRows3_sound
  change (rows_16_chunk_0 ++ rows_16_chunk_1 ++ rows_16_chunk_2).all (fastRow3 decode 16) = true
  simp only [List.all_append, all_16_fast_0, all_16_fast_1, all_16_fast_2, Bool.true_and, Bool.and_true]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem keys_16 : rowKeys3 rows_16 = expected3 decode key W 16 :=
  keysFromList3_sound decode key W 16 rows_16 (by rfl)
theorem rejected_16 : ∀ b c : Fin 49, Norm3 decode key 16 b c → (16,b,c) ∉ W → ¬ Covers (SignedK (decode ∘ tuple3 16 b c)) :=
  checkedShard3 decode key W 16 rows_16 all_16 keys_16
end Erdos934.AbelianSix.ProofData.D6_N1_7_7

/- UNCOMPILED. 45 exact stored missing-shift witnesses. -/
namespace Erdos934.AbelianSix.ProofData.D6_N1_7_7
def rows_17 : List (RejectRow3 49) := [⟨18,19,0,0,3⟩,⟨18,20,0,0,7⟩,⟨18,21,0,0,2⟩,⟨18,22,0,0,2⟩,⟨18,23,0,0,3⟩,⟨18,24,0,0,20⟩,⟨18,25,0,0,2⟩,⟨18,26,0,0,7⟩,⟨18,27,0,0,3⟩,⟨19,20,0,0,11⟩,⟨19,21,0,0,3⟩,⟨19,22,0,0,1⟩,⟨19,23,0,0,9⟩,⟨19,24,0,0,1⟩,⟨19,25,0,0,1⟩,⟨19,26,0,0,16⟩,⟨19,27,0,0,1⟩,⟨20,21,0,0,19⟩,⟨20,22,0,0,1⟩,⟨20,23,0,0,2⟩,⟨20,24,0,0,1⟩,⟨20,25,0,0,2⟩,⟨20,26,0,0,1⟩,⟨20,27,0,0,11⟩,⟨21,22,0,0,2⟩,⟨21,23,0,0,3⟩,⟨21,24,0,0,16⟩,⟨21,25,0,0,2⟩,⟨21,26,0,0,14⟩,⟨21,27,0,0,3⟩,⟨22,23,0,0,2⟩,⟨22,24,0,0,1⟩,⟨22,25,0,0,1⟩,⟨22,26,0,0,1⟩,⟨22,27,0,0,1⟩,⟨23,24,0,0,3⟩,⟨23,25,0,0,18⟩,⟨23,26,0,0,2⟩,⟨23,27,0,0,15⟩,⟨24,25,0,0,19⟩,⟨24,26,0,0,1⟩,⟨24,27,0,0,1⟩,⟨25,26,0,0,2⟩,⟨25,27,0,0,1⟩,⟨26,27,0,0,14⟩]
private def rows_17_chunk_0 : List (RejectRow3 49) := [⟨18,19,0,0,3⟩,⟨18,20,0,0,7⟩,⟨18,21,0,0,2⟩,⟨18,22,0,0,2⟩,⟨18,23,0,0,3⟩,⟨18,24,0,0,20⟩,⟨18,25,0,0,2⟩,⟨18,26,0,0,7⟩,⟨18,27,0,0,3⟩,⟨19,20,0,0,11⟩,⟨19,21,0,0,3⟩,⟨19,22,0,0,1⟩,⟨19,23,0,0,9⟩,⟨19,24,0,0,1⟩,⟨19,25,0,0,1⟩,⟨19,26,0,0,16⟩,⟨19,27,0,0,1⟩,⟨20,21,0,0,19⟩,⟨20,22,0,0,1⟩,⟨20,23,0,0,2⟩,⟨20,24,0,0,1⟩,⟨20,25,0,0,2⟩,⟨20,26,0,0,1⟩,⟨20,27,0,0,11⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem all_17_fast_0 : rows_17_chunk_0.all (fastRow3 decode 17) = true := by rfl
private def rows_17_chunk_1 : List (RejectRow3 49) := [⟨21,22,0,0,2⟩,⟨21,23,0,0,3⟩,⟨21,24,0,0,16⟩,⟨21,25,0,0,2⟩,⟨21,26,0,0,14⟩,⟨21,27,0,0,3⟩,⟨22,23,0,0,2⟩,⟨22,24,0,0,1⟩,⟨22,25,0,0,1⟩,⟨22,26,0,0,1⟩,⟨22,27,0,0,1⟩,⟨23,24,0,0,3⟩,⟨23,25,0,0,18⟩,⟨23,26,0,0,2⟩,⟨23,27,0,0,15⟩,⟨24,25,0,0,19⟩,⟨24,26,0,0,1⟩,⟨24,27,0,0,1⟩,⟨25,26,0,0,2⟩,⟨25,27,0,0,1⟩,⟨26,27,0,0,14⟩]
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
theorem rejected_17 : ∀ b c : Fin 49, Norm3 decode key 17 b c → (17,b,c) ∉ W → ¬ Covers (SignedK (decode ∘ tuple3 17 b c)) :=
  checkedShard3 decode key W 17 rows_17 all_17 keys_17
end Erdos934.AbelianSix.ProofData.D6_N1_7_7

/- UNCOMPILED. 36 exact stored missing-shift witnesses. -/
namespace Erdos934.AbelianSix.ProofData.D6_N1_7_7
def rows_18 : List (RejectRow3 49) := [⟨19,20,0,0,3⟩,⟨19,21,0,0,3⟩,⟨19,22,0,0,14⟩,⟨19,23,0,0,2⟩,⟨19,24,0,0,11⟩,⟨19,25,0,0,3⟩,⟨19,26,0,0,2⟩,⟨19,27,0,0,2⟩,⟨20,21,0,0,13⟩,⟨20,22,0,0,1⟩,⟨20,23,0,0,1⟩,⟨20,24,0,0,17⟩,⟨20,25,0,0,1⟩,⟨20,26,0,0,3⟩,⟨20,27,0,0,1⟩,⟨21,22,0,0,3⟩,⟨21,23,0,0,14⟩,⟨21,24,0,0,2⟩,⟨21,25,0,0,16⟩,⟨21,26,0,0,3⟩,⟨21,27,0,0,2⟩,⟨22,23,0,0,14⟩,⟨22,24,0,0,1⟩,⟨22,25,0,0,1⟩,⟨22,26,0,0,17⟩,⟨22,27,0,0,1⟩,⟨23,24,0,0,2⟩,⟨23,25,0,0,1⟩,⟨23,26,0,0,2⟩,⟨23,27,0,0,1⟩,⟨24,25,0,0,15⟩,⟨24,26,0,0,15⟩,⟨24,27,0,0,1⟩,⟨25,26,0,0,3⟩,⟨25,27,0,0,1⟩,⟨26,27,0,0,2⟩]
private def rows_18_chunk_0 : List (RejectRow3 49) := [⟨19,20,0,0,3⟩,⟨19,21,0,0,3⟩,⟨19,22,0,0,14⟩,⟨19,23,0,0,2⟩,⟨19,24,0,0,11⟩,⟨19,25,0,0,3⟩,⟨19,26,0,0,2⟩,⟨19,27,0,0,2⟩,⟨20,21,0,0,13⟩,⟨20,22,0,0,1⟩,⟨20,23,0,0,1⟩,⟨20,24,0,0,17⟩,⟨20,25,0,0,1⟩,⟨20,26,0,0,3⟩,⟨20,27,0,0,1⟩,⟨21,22,0,0,3⟩,⟨21,23,0,0,14⟩,⟨21,24,0,0,2⟩,⟨21,25,0,0,16⟩,⟨21,26,0,0,3⟩,⟨21,27,0,0,2⟩,⟨22,23,0,0,14⟩,⟨22,24,0,0,1⟩,⟨22,25,0,0,1⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem all_18_fast_0 : rows_18_chunk_0.all (fastRow3 decode 18) = true := by rfl
private def rows_18_chunk_1 : List (RejectRow3 49) := [⟨22,26,0,0,17⟩,⟨22,27,0,0,1⟩,⟨23,24,0,0,2⟩,⟨23,25,0,0,1⟩,⟨23,26,0,0,2⟩,⟨23,27,0,0,1⟩,⟨24,25,0,0,15⟩,⟨24,26,0,0,15⟩,⟨24,27,0,0,1⟩,⟨25,26,0,0,3⟩,⟨25,27,0,0,1⟩,⟨26,27,0,0,2⟩]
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
theorem rejected_18 : ∀ b c : Fin 49, Norm3 decode key 18 b c → (18,b,c) ∉ W → ¬ Covers (SignedK (decode ∘ tuple3 18 b c)) :=
  checkedShard3 decode key W 18 rows_18 all_18 keys_18
end Erdos934.AbelianSix.ProofData.D6_N1_7_7

/- UNCOMPILED. 28 exact stored missing-shift witnesses. -/
namespace Erdos934.AbelianSix.ProofData.D6_N1_7_7
def rows_19 : List (RejectRow3 49) := [⟨20,21,0,0,2⟩,⟨20,22,0,0,8⟩,⟨20,23,0,0,3⟩,⟨20,24,0,0,2⟩,⟨20,25,0,0,2⟩,⟨20,26,0,0,3⟩,⟨20,27,0,0,15⟩,⟨21,22,0,0,2⟩,⟨21,23,0,0,1⟩,⟨21,24,0,0,2⟩,⟨21,25,0,0,1⟩,⟨21,26,0,0,15⟩,⟨21,27,0,0,14⟩,⟨22,23,0,0,16⟩,⟨22,24,0,0,16⟩,⟨22,25,0,0,1⟩,⟨22,26,0,0,2⟩,⟨22,27,0,0,1⟩,⟨23,24,0,0,3⟩,⟨23,25,0,0,1⟩,⟨23,26,0,0,17⟩,⟨23,27,0,0,1⟩,⟨24,25,0,0,2⟩,⟨24,26,0,0,3⟩,⟨24,27,0,0,14⟩,⟨25,26,0,0,2⟩,⟨25,27,0,0,1⟩,⟨26,27,0,0,3⟩]
private def rows_19_chunk_0 : List (RejectRow3 49) := [⟨20,21,0,0,2⟩,⟨20,22,0,0,8⟩,⟨20,23,0,0,3⟩,⟨20,24,0,0,2⟩,⟨20,25,0,0,2⟩,⟨20,26,0,0,3⟩,⟨20,27,0,0,15⟩,⟨21,22,0,0,2⟩,⟨21,23,0,0,1⟩,⟨21,24,0,0,2⟩,⟨21,25,0,0,1⟩,⟨21,26,0,0,15⟩,⟨21,27,0,0,14⟩,⟨22,23,0,0,16⟩,⟨22,24,0,0,16⟩,⟨22,25,0,0,1⟩,⟨22,26,0,0,2⟩,⟨22,27,0,0,1⟩,⟨23,24,0,0,3⟩,⟨23,25,0,0,1⟩,⟨23,26,0,0,17⟩,⟨23,27,0,0,1⟩,⟨24,25,0,0,2⟩,⟨24,26,0,0,3⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem all_19_fast_0 : rows_19_chunk_0.all (fastRow3 decode 19) = true := by rfl
private def rows_19_chunk_1 : List (RejectRow3 49) := [⟨24,27,0,0,14⟩,⟨25,26,0,0,2⟩,⟨25,27,0,0,1⟩,⟨26,27,0,0,3⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem all_19_fast_1 : rows_19_chunk_1.all (fastRow3 decode 19) = true := by rfl
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem all_19 : rows_19.all (checkRow3 decode 19) = true := by
  apply fastRows3_sound
  change (rows_19_chunk_0 ++ rows_19_chunk_1).all (fastRow3 decode 19) = true
  simp only [List.all_append, all_19_fast_0, all_19_fast_1, Bool.true_and, Bool.and_true]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem keys_19 : rowKeys3 rows_19 = expected3 decode key W 19 :=
  keysFromList3_sound decode key W 19 rows_19 (by rfl)
theorem rejected_19 : ∀ b c : Fin 49, Norm3 decode key 19 b c → (19,b,c) ∉ W → ¬ Covers (SignedK (decode ∘ tuple3 19 b c)) :=
  checkedShard3 decode key W 19 rows_19 all_19 keys_19
end Erdos934.AbelianSix.ProofData.D6_N1_7_7

