import FastReject
import Erdos934Cert.D6_C47_Base
/- UNCOMPILED. 91 exact stored missing-shift witnesses. -/
namespace Erdos934.AbelianSix.ProofData.D6_C47
def rows_9 : List (RejectRow3 47) := [⟨10,11,0,0,3⟩,⟨10,12,0,0,4⟩,⟨10,13,0,0,2⟩,⟨10,14,0,0,2⟩,⟨10,15,0,0,2⟩,⟨10,16,0,0,4⟩,⟨10,17,0,0,3⟩,⟨10,18,0,0,3⟩,⟨10,19,0,0,2⟩,⟨10,20,0,0,3⟩,⟨10,21,0,0,6⟩,⟨10,22,0,0,2⟩,⟨10,23,0,0,2⟩,⟨11,12,0,0,4⟩,⟨11,13,0,0,1⟩,⟨11,14,0,0,1⟩,⟨11,15,0,0,1⟩,⟨11,16,0,0,1⟩,⟨11,17,0,0,5⟩,⟨11,18,0,0,1⟩,⟨11,19,0,0,3⟩,⟨11,20,0,0,1⟩,⟨11,21,1,1,3⟩,⟨11,22,0,0,1⟩,⟨11,23,0,0,17⟩,⟨12,13,0,0,2⟩,⟨12,14,0,0,1⟩,⟨12,15,0,0,1⟩,⟨12,16,0,0,1⟩,⟨12,17,0,0,2⟩,⟨12,18,0,0,1⟩,⟨12,19,0,0,4⟩,⟨12,20,0,0,4⟩,⟨12,21,0,0,1⟩,⟨12,22,0,0,2⟩,⟨12,23,0,0,4⟩,⟨13,14,0,0,2⟩,⟨13,15,0,0,1⟩,⟨13,16,0,0,1⟩,⟨13,17,0,0,2⟩,⟨13,18,0,0,1⟩,⟨13,19,0,0,2⟩,⟨13,20,0,0,1⟩,⟨13,21,0,0,2⟩,⟨13,22,0,0,1⟩,⟨13,23,0,0,3⟩,⟨14,15,0,0,2⟩,⟨14,16,0,0,1⟩,⟨14,17,0,0,2⟩,⟨14,18,0,0,1⟩,⟨14,19,0,0,2⟩,⟨14,20,0,0,1⟩,⟨14,21,0,0,1⟩,⟨14,22,0,0,21⟩,⟨14,23,0,0,2⟩,⟨15,16,0,0,4⟩,⟨15,17,0,0,5⟩,⟨15,18,0,0,1⟩,⟨15,19,0,0,2⟩,⟨15,20,0,0,1⟩,⟨15,21,0,0,1⟩,⟨15,22,0,0,5⟩,⟨15,23,0,0,2⟩,⟨16,17,0,0,3⟩,⟨16,18,0,0,1⟩,⟨16,19,0,0,4⟩,⟨16,20,0,0,1⟩,⟨16,21,0,0,11⟩,⟨16,22,0,0,1⟩,⟨16,23,0,0,3⟩,⟨17,18,0,0,5⟩,⟨17,19,0,0,3⟩,⟨17,20,0,0,5⟩,⟨17,21,0,0,2⟩,⟨17,22,0,0,2⟩,⟨17,23,0,0,11⟩,⟨18,19,0,0,3⟩,⟨18,20,0,0,1⟩,⟨18,21,0,0,7⟩,⟨18,22,0,0,1⟩,⟨18,23,0,0,7⟩,⟨19,20,0,0,3⟩,⟨19,21,0,0,6⟩,⟨19,22,0,0,2⟩,⟨19,23,0,0,2⟩,⟨20,21,0,0,13⟩,⟨20,22,0,0,1⟩,⟨20,23,0,0,17⟩,⟨21,22,0,0,2⟩,⟨21,23,0,0,13⟩,⟨22,23,0,0,17⟩]
private def rows_9_chunk_0 : List (RejectRow3 47) := [⟨10,11,0,0,3⟩,⟨10,12,0,0,4⟩,⟨10,13,0,0,2⟩,⟨10,14,0,0,2⟩,⟨10,15,0,0,2⟩,⟨10,16,0,0,4⟩,⟨10,17,0,0,3⟩,⟨10,18,0,0,3⟩,⟨10,19,0,0,2⟩,⟨10,20,0,0,3⟩,⟨10,21,0,0,6⟩,⟨10,22,0,0,2⟩,⟨10,23,0,0,2⟩,⟨11,12,0,0,4⟩,⟨11,13,0,0,1⟩,⟨11,14,0,0,1⟩,⟨11,15,0,0,1⟩,⟨11,16,0,0,1⟩,⟨11,17,0,0,5⟩,⟨11,18,0,0,1⟩,⟨11,19,0,0,3⟩,⟨11,20,0,0,1⟩,⟨11,21,1,1,3⟩,⟨11,22,0,0,1⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem all_9_fast_0 : rows_9_chunk_0.all (fastRow3 decode 9) = true := by rfl
private def rows_9_chunk_1 : List (RejectRow3 47) := [⟨11,23,0,0,17⟩,⟨12,13,0,0,2⟩,⟨12,14,0,0,1⟩,⟨12,15,0,0,1⟩,⟨12,16,0,0,1⟩,⟨12,17,0,0,2⟩,⟨12,18,0,0,1⟩,⟨12,19,0,0,4⟩,⟨12,20,0,0,4⟩,⟨12,21,0,0,1⟩,⟨12,22,0,0,2⟩,⟨12,23,0,0,4⟩,⟨13,14,0,0,2⟩,⟨13,15,0,0,1⟩,⟨13,16,0,0,1⟩,⟨13,17,0,0,2⟩,⟨13,18,0,0,1⟩,⟨13,19,0,0,2⟩,⟨13,20,0,0,1⟩,⟨13,21,0,0,2⟩,⟨13,22,0,0,1⟩,⟨13,23,0,0,3⟩,⟨14,15,0,0,2⟩,⟨14,16,0,0,1⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem all_9_fast_1 : rows_9_chunk_1.all (fastRow3 decode 9) = true := by rfl
private def rows_9_chunk_2 : List (RejectRow3 47) := [⟨14,17,0,0,2⟩,⟨14,18,0,0,1⟩,⟨14,19,0,0,2⟩,⟨14,20,0,0,1⟩,⟨14,21,0,0,1⟩,⟨14,22,0,0,21⟩,⟨14,23,0,0,2⟩,⟨15,16,0,0,4⟩,⟨15,17,0,0,5⟩,⟨15,18,0,0,1⟩,⟨15,19,0,0,2⟩,⟨15,20,0,0,1⟩,⟨15,21,0,0,1⟩,⟨15,22,0,0,5⟩,⟨15,23,0,0,2⟩,⟨16,17,0,0,3⟩,⟨16,18,0,0,1⟩,⟨16,19,0,0,4⟩,⟨16,20,0,0,1⟩,⟨16,21,0,0,11⟩,⟨16,22,0,0,1⟩,⟨16,23,0,0,3⟩,⟨17,18,0,0,5⟩,⟨17,19,0,0,3⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem all_9_fast_2 : rows_9_chunk_2.all (fastRow3 decode 9) = true := by rfl
private def rows_9_chunk_3 : List (RejectRow3 47) := [⟨17,20,0,0,5⟩,⟨17,21,0,0,2⟩,⟨17,22,0,0,2⟩,⟨17,23,0,0,11⟩,⟨18,19,0,0,3⟩,⟨18,20,0,0,1⟩,⟨18,21,0,0,7⟩,⟨18,22,0,0,1⟩,⟨18,23,0,0,7⟩,⟨19,20,0,0,3⟩,⟨19,21,0,0,6⟩,⟨19,22,0,0,2⟩,⟨19,23,0,0,2⟩,⟨20,21,0,0,13⟩,⟨20,22,0,0,1⟩,⟨20,23,0,0,17⟩,⟨21,22,0,0,2⟩,⟨21,23,0,0,13⟩,⟨22,23,0,0,17⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem all_9_fast_3 : rows_9_chunk_3.all (fastRow3 decode 9) = true := by rfl
theorem all_9 : rows_9.all (checkRow3 decode 9) = true := by
  apply fastRows3_sound
  change (rows_9_chunk_0 ++ rows_9_chunk_1 ++ rows_9_chunk_2 ++ rows_9_chunk_3).all (fastRow3 decode 9) = true
  simp only [List.all_append, all_9_fast_0, all_9_fast_1, all_9_fast_2, all_9_fast_3, Bool.true_and, Bool.and_true]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem keys_9 : rowKeys3 rows_9 = expected3 decode key W 9 := by decide
theorem rejected_9 : ∀ b c : Fin 47, Norm3 decode key 9 b c → (9,b,c) ∉ W → ¬ Covers (SignedK (decode ∘ tuple3 9 b c)) :=
  checkedShard3 decode key W 9 rows_9 all_9 keys_9
end Erdos934.AbelianSix.ProofData.D6_C47

/- UNCOMPILED. 78 exact stored missing-shift witnesses. -/
namespace Erdos934.AbelianSix.ProofData.D6_C47
def rows_10 : List (RejectRow3 47) := [⟨11,12,0,0,3⟩,⟨11,13,0,0,4⟩,⟨11,14,0,0,2⟩,⟨11,15,0,0,2⟩,⟨11,16,0,0,2⟩,⟨11,17,0,0,2⟩,⟨11,18,0,0,4⟩,⟨11,19,0,0,3⟩,⟨11,20,0,0,2⟩,⟨11,21,0,0,2⟩,⟨11,22,0,0,6⟩,⟨11,23,0,0,5⟩,⟨12,13,0,0,4⟩,⟨12,14,0,0,1⟩,⟨12,15,0,0,1⟩,⟨12,16,0,0,1⟩,⟨12,17,0,0,1⟩,⟨12,18,0,0,3⟩,⟨12,19,0,0,4⟩,⟨12,20,0,0,1⟩,⟨12,21,0,0,3⟩,⟨12,22,0,0,1⟩,⟨12,23,0,0,5⟩,⟨13,14,0,0,2⟩,⟨13,15,0,0,1⟩,⟨13,16,0,0,1⟩,⟨13,17,0,0,1⟩,⟨13,18,0,0,4⟩,⟨13,19,0,0,2⟩,⟨13,20,0,0,1⟩,⟨13,21,0,0,4⟩,⟨13,22,0,0,4⟩,⟨13,23,0,0,2⟩,⟨14,15,0,0,2⟩,⟨14,16,0,0,1⟩,⟨14,17,0,0,1⟩,⟨14,18,0,0,3⟩,⟨14,19,0,0,2⟩,⟨14,20,0,0,1⟩,⟨14,21,0,0,8⟩,⟨14,22,0,0,16⟩,⟨14,23,0,0,2⟩,⟨15,16,0,0,2⟩,⟨15,17,0,0,1⟩,⟨15,18,0,0,6⟩,⟨15,19,0,0,2⟩,⟨15,20,0,0,1⟩,⟨15,21,0,0,2⟩,⟨15,22,0,0,1⟩,⟨15,23,0,0,6⟩,⟨16,17,0,0,2⟩,⟨16,18,0,0,7⟩,⟨16,19,0,0,14⟩,⟨16,20,0,0,2⟩,⟨16,21,0,0,2⟩,⟨16,22,0,0,8⟩,⟨16,23,0,0,12⟩,⟨17,18,0,0,4⟩,⟨17,19,0,0,4⟩,⟨17,20,0,0,1⟩,⟨17,21,0,0,2⟩,⟨17,22,0,0,1⟩,⟨17,23,0,0,2⟩,⟨18,19,0,0,3⟩,⟨18,20,0,0,4⟩,⟨18,21,0,0,4⟩,⟨18,22,0,0,16⟩,⟨18,23,0,0,7⟩,⟨19,20,0,0,4⟩,⟨19,21,0,0,4⟩,⟨19,22,0,0,11⟩,⟨19,23,0,0,2⟩,⟨20,21,0,0,2⟩,⟨20,22,0,0,1⟩,⟨20,23,0,0,2⟩,⟨21,22,0,0,8⟩,⟨21,23,0,0,18⟩,⟨22,23,0,0,6⟩]
private def rows_10_chunk_0 : List (RejectRow3 47) := [⟨11,12,0,0,3⟩,⟨11,13,0,0,4⟩,⟨11,14,0,0,2⟩,⟨11,15,0,0,2⟩,⟨11,16,0,0,2⟩,⟨11,17,0,0,2⟩,⟨11,18,0,0,4⟩,⟨11,19,0,0,3⟩,⟨11,20,0,0,2⟩,⟨11,21,0,0,2⟩,⟨11,22,0,0,6⟩,⟨11,23,0,0,5⟩,⟨12,13,0,0,4⟩,⟨12,14,0,0,1⟩,⟨12,15,0,0,1⟩,⟨12,16,0,0,1⟩,⟨12,17,0,0,1⟩,⟨12,18,0,0,3⟩,⟨12,19,0,0,4⟩,⟨12,20,0,0,1⟩,⟨12,21,0,0,3⟩,⟨12,22,0,0,1⟩,⟨12,23,0,0,5⟩,⟨13,14,0,0,2⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem all_10_fast_0 : rows_10_chunk_0.all (fastRow3 decode 10) = true := by rfl
private def rows_10_chunk_1 : List (RejectRow3 47) := [⟨13,15,0,0,1⟩,⟨13,16,0,0,1⟩,⟨13,17,0,0,1⟩,⟨13,18,0,0,4⟩,⟨13,19,0,0,2⟩,⟨13,20,0,0,1⟩,⟨13,21,0,0,4⟩,⟨13,22,0,0,4⟩,⟨13,23,0,0,2⟩,⟨14,15,0,0,2⟩,⟨14,16,0,0,1⟩,⟨14,17,0,0,1⟩,⟨14,18,0,0,3⟩,⟨14,19,0,0,2⟩,⟨14,20,0,0,1⟩,⟨14,21,0,0,8⟩,⟨14,22,0,0,16⟩,⟨14,23,0,0,2⟩,⟨15,16,0,0,2⟩,⟨15,17,0,0,1⟩,⟨15,18,0,0,6⟩,⟨15,19,0,0,2⟩,⟨15,20,0,0,1⟩,⟨15,21,0,0,2⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem all_10_fast_1 : rows_10_chunk_1.all (fastRow3 decode 10) = true := by rfl
private def rows_10_chunk_2 : List (RejectRow3 47) := [⟨15,22,0,0,1⟩,⟨15,23,0,0,6⟩,⟨16,17,0,0,2⟩,⟨16,18,0,0,7⟩,⟨16,19,0,0,14⟩,⟨16,20,0,0,2⟩,⟨16,21,0,0,2⟩,⟨16,22,0,0,8⟩,⟨16,23,0,0,12⟩,⟨17,18,0,0,4⟩,⟨17,19,0,0,4⟩,⟨17,20,0,0,1⟩,⟨17,21,0,0,2⟩,⟨17,22,0,0,1⟩,⟨17,23,0,0,2⟩,⟨18,19,0,0,3⟩,⟨18,20,0,0,4⟩,⟨18,21,0,0,4⟩,⟨18,22,0,0,16⟩,⟨18,23,0,0,7⟩,⟨19,20,0,0,4⟩,⟨19,21,0,0,4⟩,⟨19,22,0,0,11⟩,⟨19,23,0,0,2⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem all_10_fast_2 : rows_10_chunk_2.all (fastRow3 decode 10) = true := by rfl
private def rows_10_chunk_3 : List (RejectRow3 47) := [⟨20,21,0,0,2⟩,⟨20,22,0,0,1⟩,⟨20,23,0,0,2⟩,⟨21,22,0,0,8⟩,⟨21,23,0,0,18⟩,⟨22,23,0,0,6⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem all_10_fast_3 : rows_10_chunk_3.all (fastRow3 decode 10) = true := by rfl
theorem all_10 : rows_10.all (checkRow3 decode 10) = true := by
  apply fastRows3_sound
  change (rows_10_chunk_0 ++ rows_10_chunk_1 ++ rows_10_chunk_2 ++ rows_10_chunk_3).all (fastRow3 decode 10) = true
  simp only [List.all_append, all_10_fast_0, all_10_fast_1, all_10_fast_2, all_10_fast_3, Bool.true_and, Bool.and_true]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem keys_10 : rowKeys3 rows_10 = expected3 decode key W 10 := by decide
theorem rejected_10 : ∀ b c : Fin 47, Norm3 decode key 10 b c → (10,b,c) ∉ W → ¬ Covers (SignedK (decode ∘ tuple3 10 b c)) :=
  checkedShard3 decode key W 10 rows_10 all_10 keys_10
end Erdos934.AbelianSix.ProofData.D6_C47

/- UNCOMPILED. 66 exact stored missing-shift witnesses. -/
namespace Erdos934.AbelianSix.ProofData.D6_C47
def rows_11 : List (RejectRow3 47) := [⟨12,13,0,0,3⟩,⟨12,14,0,0,4⟩,⟨12,15,0,0,2⟩,⟨12,16,0,0,2⟩,⟨12,17,0,0,3⟩,⟨12,18,0,0,2⟩,⟨12,19,0,0,15⟩,⟨12,20,0,0,6⟩,⟨12,21,0,0,7⟩,⟨12,22,0,0,4⟩,⟨12,23,0,0,3⟩,⟨13,14,0,0,4⟩,⟨13,15,0,0,1⟩,⟨13,16,0,0,1⟩,⟨13,17,0,0,1⟩,⟨13,18,0,0,1⟩,⟨13,19,0,0,1⟩,⟨13,20,0,0,1⟩,⟨13,21,0,0,7⟩,⟨13,22,0,0,4⟩,⟨13,23,0,0,3⟩,⟨14,15,0,0,2⟩,⟨14,16,0,0,1⟩,⟨14,17,0,0,1⟩,⟨14,18,0,0,1⟩,⟨14,19,0,0,1⟩,⟨14,20,0,0,1⟩,⟨14,21,0,0,2⟩,⟨14,22,0,0,1⟩,⟨14,23,0,0,4⟩,⟨15,16,0,0,2⟩,⟨15,17,0,0,1⟩,⟨15,18,0,0,1⟩,⟨15,19,0,0,1⟩,⟨15,20,0,0,3⟩,⟨15,21,0,0,2⟩,⟨15,22,0,0,2⟩,⟨15,23,0,0,5⟩,⟨16,17,0,0,7⟩,⟨16,18,0,0,1⟩,⟨16,19,0,0,7⟩,⟨16,20,0,0,1⟩,⟨16,21,0,0,2⟩,⟨16,22,0,0,1⟩,⟨16,23,0,0,17⟩,⟨17,18,0,0,3⟩,⟨17,19,0,0,1⟩,⟨17,20,0,0,12⟩,⟨17,21,0,0,3⟩,⟨17,22,0,0,1⟩,⟨17,23,0,0,3⟩,⟨18,19,0,0,5⟩,⟨18,20,0,0,1⟩,⟨18,21,0,0,2⟩,⟨18,22,0,0,1⟩,⟨18,23,0,0,3⟩,⟨19,20,0,0,13⟩,⟨19,21,0,0,12⟩,⟨19,22,0,0,1⟩,⟨19,23,0,0,18⟩,⟨20,21,0,0,3⟩,⟨20,22,0,0,1⟩,⟨20,23,0,0,6⟩,⟨21,22,0,0,2⟩,⟨21,23,0,0,7⟩,⟨22,23,0,0,4⟩]
private def rows_11_chunk_0 : List (RejectRow3 47) := [⟨12,13,0,0,3⟩,⟨12,14,0,0,4⟩,⟨12,15,0,0,2⟩,⟨12,16,0,0,2⟩,⟨12,17,0,0,3⟩,⟨12,18,0,0,2⟩,⟨12,19,0,0,15⟩,⟨12,20,0,0,6⟩,⟨12,21,0,0,7⟩,⟨12,22,0,0,4⟩,⟨12,23,0,0,3⟩,⟨13,14,0,0,4⟩,⟨13,15,0,0,1⟩,⟨13,16,0,0,1⟩,⟨13,17,0,0,1⟩,⟨13,18,0,0,1⟩,⟨13,19,0,0,1⟩,⟨13,20,0,0,1⟩,⟨13,21,0,0,7⟩,⟨13,22,0,0,4⟩,⟨13,23,0,0,3⟩,⟨14,15,0,0,2⟩,⟨14,16,0,0,1⟩,⟨14,17,0,0,1⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem all_11_fast_0 : rows_11_chunk_0.all (fastRow3 decode 11) = true := by rfl
private def rows_11_chunk_1 : List (RejectRow3 47) := [⟨14,18,0,0,1⟩,⟨14,19,0,0,1⟩,⟨14,20,0,0,1⟩,⟨14,21,0,0,2⟩,⟨14,22,0,0,1⟩,⟨14,23,0,0,4⟩,⟨15,16,0,0,2⟩,⟨15,17,0,0,1⟩,⟨15,18,0,0,1⟩,⟨15,19,0,0,1⟩,⟨15,20,0,0,3⟩,⟨15,21,0,0,2⟩,⟨15,22,0,0,2⟩,⟨15,23,0,0,5⟩,⟨16,17,0,0,7⟩,⟨16,18,0,0,1⟩,⟨16,19,0,0,7⟩,⟨16,20,0,0,1⟩,⟨16,21,0,0,2⟩,⟨16,22,0,0,1⟩,⟨16,23,0,0,17⟩,⟨17,18,0,0,3⟩,⟨17,19,0,0,1⟩,⟨17,20,0,0,12⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem all_11_fast_1 : rows_11_chunk_1.all (fastRow3 decode 11) = true := by rfl
private def rows_11_chunk_2 : List (RejectRow3 47) := [⟨17,21,0,0,3⟩,⟨17,22,0,0,1⟩,⟨17,23,0,0,3⟩,⟨18,19,0,0,5⟩,⟨18,20,0,0,1⟩,⟨18,21,0,0,2⟩,⟨18,22,0,0,1⟩,⟨18,23,0,0,3⟩,⟨19,20,0,0,13⟩,⟨19,21,0,0,12⟩,⟨19,22,0,0,1⟩,⟨19,23,0,0,18⟩,⟨20,21,0,0,3⟩,⟨20,22,0,0,1⟩,⟨20,23,0,0,6⟩,⟨21,22,0,0,2⟩,⟨21,23,0,0,7⟩,⟨22,23,0,0,4⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem all_11_fast_2 : rows_11_chunk_2.all (fastRow3 decode 11) = true := by rfl
theorem all_11 : rows_11.all (checkRow3 decode 11) = true := by
  apply fastRows3_sound
  change (rows_11_chunk_0 ++ rows_11_chunk_1 ++ rows_11_chunk_2).all (fastRow3 decode 11) = true
  simp only [List.all_append, all_11_fast_0, all_11_fast_1, all_11_fast_2, Bool.true_and, Bool.and_true]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem keys_11 : rowKeys3 rows_11 = expected3 decode key W 11 := by decide
theorem rejected_11 : ∀ b c : Fin 47, Norm3 decode key 11 b c → (11,b,c) ∉ W → ¬ Covers (SignedK (decode ∘ tuple3 11 b c)) :=
  checkedShard3 decode key W 11 rows_11 all_11 keys_11
end Erdos934.AbelianSix.ProofData.D6_C47

/- UNCOMPILED. 55 exact stored missing-shift witnesses. -/
namespace Erdos934.AbelianSix.ProofData.D6_C47
def rows_12 : List (RejectRow3 47) := [⟨13,14,0,0,3⟩,⟨13,15,0,0,4⟩,⟨13,16,0,0,2⟩,⟨13,17,0,0,2⟩,⟨13,18,0,0,2⟩,⟨13,19,0,0,2⟩,⟨13,20,0,0,6⟩,⟨13,21,0,0,6⟩,⟨13,22,0,0,4⟩,⟨13,23,0,0,3⟩,⟨14,15,0,0,4⟩,⟨14,16,0,0,1⟩,⟨14,17,0,0,8⟩,⟨14,18,0,0,13⟩,⟨14,19,0,0,1⟩,⟨14,20,0,0,17⟩,⟨14,21,0,0,1⟩,⟨14,22,0,0,5⟩,⟨14,23,0,0,4⟩,⟨15,16,0,0,2⟩,⟨15,17,0,0,4⟩,⟨15,18,0,0,4⟩,⟨15,19,0,0,2⟩,⟨15,20,0,0,1⟩,⟨15,21,0,0,4⟩,⟨15,22,0,0,4⟩,⟨15,23,0,0,2⟩,⟨16,17,0,0,9⟩,⟨16,18,0,0,9⟩,⟨16,19,0,0,1⟩,⟨16,20,0,0,2⟩,⟨16,21,0,0,1⟩,⟨16,22,0,0,5⟩,⟨16,23,0,0,2⟩,⟨17,18,0,0,2⟩,⟨17,19,0,0,8⟩,⟨17,20,0,0,14⟩,⟨17,21,0,0,10⟩,⟨17,22,0,0,14⟩,⟨17,23,0,0,2⟩,⟨18,19,0,0,8⟩,⟨18,20,0,0,13⟩,⟨18,21,0,0,10⟩,⟨18,22,0,0,14⟩,⟨18,23,0,0,2⟩,⟨19,20,0,0,2⟩,⟨19,21,0,0,1⟩,⟨19,22,0,0,8⟩,⟨19,23,0,0,2⟩,⟨20,21,0,0,10⟩,⟨20,22,0,0,6⟩,⟨20,23,0,0,2⟩,⟨21,22,0,0,6⟩,⟨21,23,0,0,4⟩,⟨22,23,0,0,4⟩]
private def rows_12_chunk_0 : List (RejectRow3 47) := [⟨13,14,0,0,3⟩,⟨13,15,0,0,4⟩,⟨13,16,0,0,2⟩,⟨13,17,0,0,2⟩,⟨13,18,0,0,2⟩,⟨13,19,0,0,2⟩,⟨13,20,0,0,6⟩,⟨13,21,0,0,6⟩,⟨13,22,0,0,4⟩,⟨13,23,0,0,3⟩,⟨14,15,0,0,4⟩,⟨14,16,0,0,1⟩,⟨14,17,0,0,8⟩,⟨14,18,0,0,13⟩,⟨14,19,0,0,1⟩,⟨14,20,0,0,17⟩,⟨14,21,0,0,1⟩,⟨14,22,0,0,5⟩,⟨14,23,0,0,4⟩,⟨15,16,0,0,2⟩,⟨15,17,0,0,4⟩,⟨15,18,0,0,4⟩,⟨15,19,0,0,2⟩,⟨15,20,0,0,1⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem all_12_fast_0 : rows_12_chunk_0.all (fastRow3 decode 12) = true := by rfl
private def rows_12_chunk_1 : List (RejectRow3 47) := [⟨15,21,0,0,4⟩,⟨15,22,0,0,4⟩,⟨15,23,0,0,2⟩,⟨16,17,0,0,9⟩,⟨16,18,0,0,9⟩,⟨16,19,0,0,1⟩,⟨16,20,0,0,2⟩,⟨16,21,0,0,1⟩,⟨16,22,0,0,5⟩,⟨16,23,0,0,2⟩,⟨17,18,0,0,2⟩,⟨17,19,0,0,8⟩,⟨17,20,0,0,14⟩,⟨17,21,0,0,10⟩,⟨17,22,0,0,14⟩,⟨17,23,0,0,2⟩,⟨18,19,0,0,8⟩,⟨18,20,0,0,13⟩,⟨18,21,0,0,10⟩,⟨18,22,0,0,14⟩,⟨18,23,0,0,2⟩,⟨19,20,0,0,2⟩,⟨19,21,0,0,1⟩,⟨19,22,0,0,8⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem all_12_fast_1 : rows_12_chunk_1.all (fastRow3 decode 12) = true := by rfl
private def rows_12_chunk_2 : List (RejectRow3 47) := [⟨19,23,0,0,2⟩,⟨20,21,0,0,10⟩,⟨20,22,0,0,6⟩,⟨20,23,0,0,2⟩,⟨21,22,0,0,6⟩,⟨21,23,0,0,4⟩,⟨22,23,0,0,4⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem all_12_fast_2 : rows_12_chunk_2.all (fastRow3 decode 12) = true := by rfl
theorem all_12 : rows_12.all (checkRow3 decode 12) = true := by
  apply fastRows3_sound
  change (rows_12_chunk_0 ++ rows_12_chunk_1 ++ rows_12_chunk_2).all (fastRow3 decode 12) = true
  simp only [List.all_append, all_12_fast_0, all_12_fast_1, all_12_fast_2, Bool.true_and, Bool.and_true]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem keys_12 : rowKeys3 rows_12 = expected3 decode key W 12 := by decide
theorem rejected_12 : ∀ b c : Fin 47, Norm3 decode key 12 b c → (12,b,c) ∉ W → ¬ Covers (SignedK (decode ∘ tuple3 12 b c)) :=
  checkedShard3 decode key W 12 rows_12 all_12 keys_12
end Erdos934.AbelianSix.ProofData.D6_C47

/- UNCOMPILED. 45 exact stored missing-shift witnesses. -/
namespace Erdos934.AbelianSix.ProofData.D6_C47
def rows_13 : List (RejectRow3 47) := [⟨14,15,0,0,3⟩,⟨14,16,0,0,9⟩,⟨14,17,0,0,2⟩,⟨14,18,0,0,10⟩,⟨14,19,0,0,3⟩,⟨14,20,0,0,2⟩,⟨14,21,0,0,2⟩,⟨14,22,0,0,17⟩,⟨14,23,0,0,5⟩,⟨15,16,0,0,7⟩,⟨15,17,0,0,1⟩,⟨15,18,0,0,7⟩,⟨15,19,0,0,1⟩,⟨15,20,0,0,3⟩,⟨15,21,0,0,1⟩,⟨15,22,0,0,5⟩,⟨15,23,0,0,7⟩,⟨16,17,0,0,6⟩,⟨16,18,0,0,1⟩,⟨16,19,0,0,11⟩,⟨16,20,0,0,12⟩,⟨16,21,0,0,1⟩,⟨16,22,0,0,11⟩,⟨16,23,0,0,4⟩,⟨17,18,0,0,6⟩,⟨17,19,0,0,1⟩,⟨17,20,0,0,2⟩,⟨17,21,0,0,1⟩,⟨17,22,0,0,2⟩,⟨17,23,0,0,5⟩,⟨18,19,0,0,17⟩,⟨18,20,0,0,10⟩,⟨18,21,0,0,1⟩,⟨18,22,0,0,14⟩,⟨18,23,0,0,4⟩,⟨19,20,0,0,3⟩,⟨19,21,0,0,1⟩,⟨19,22,0,0,5⟩,⟨19,23,0,0,16⟩,⟨20,21,0,0,2⟩,⟨20,22,0,0,17⟩,⟨20,23,0,0,5⟩,⟨21,22,0,0,2⟩,⟨21,23,0,0,4⟩,⟨22,23,0,0,5⟩]
private def rows_13_chunk_0 : List (RejectRow3 47) := [⟨14,15,0,0,3⟩,⟨14,16,0,0,9⟩,⟨14,17,0,0,2⟩,⟨14,18,0,0,10⟩,⟨14,19,0,0,3⟩,⟨14,20,0,0,2⟩,⟨14,21,0,0,2⟩,⟨14,22,0,0,17⟩,⟨14,23,0,0,5⟩,⟨15,16,0,0,7⟩,⟨15,17,0,0,1⟩,⟨15,18,0,0,7⟩,⟨15,19,0,0,1⟩,⟨15,20,0,0,3⟩,⟨15,21,0,0,1⟩,⟨15,22,0,0,5⟩,⟨15,23,0,0,7⟩,⟨16,17,0,0,6⟩,⟨16,18,0,0,1⟩,⟨16,19,0,0,11⟩,⟨16,20,0,0,12⟩,⟨16,21,0,0,1⟩,⟨16,22,0,0,11⟩,⟨16,23,0,0,4⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem all_13_fast_0 : rows_13_chunk_0.all (fastRow3 decode 13) = true := by rfl
private def rows_13_chunk_1 : List (RejectRow3 47) := [⟨17,18,0,0,6⟩,⟨17,19,0,0,1⟩,⟨17,20,0,0,2⟩,⟨17,21,0,0,1⟩,⟨17,22,0,0,2⟩,⟨17,23,0,0,5⟩,⟨18,19,0,0,17⟩,⟨18,20,0,0,10⟩,⟨18,21,0,0,1⟩,⟨18,22,0,0,14⟩,⟨18,23,0,0,4⟩,⟨19,20,0,0,3⟩,⟨19,21,0,0,1⟩,⟨19,22,0,0,5⟩,⟨19,23,0,0,16⟩,⟨20,21,0,0,2⟩,⟨20,22,0,0,17⟩,⟨20,23,0,0,5⟩,⟨21,22,0,0,2⟩,⟨21,23,0,0,4⟩,⟨22,23,0,0,5⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem all_13_fast_1 : rows_13_chunk_1.all (fastRow3 decode 13) = true := by rfl
theorem all_13 : rows_13.all (checkRow3 decode 13) = true := by
  apply fastRows3_sound
  change (rows_13_chunk_0 ++ rows_13_chunk_1).all (fastRow3 decode 13) = true
  simp only [List.all_append, all_13_fast_0, all_13_fast_1, Bool.true_and, Bool.and_true]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem keys_13 : rowKeys3 rows_13 = expected3 decode key W 13 := by decide
theorem rejected_13 : ∀ b c : Fin 47, Norm3 decode key 13 b c → (13,b,c) ∉ W → ¬ Covers (SignedK (decode ∘ tuple3 13 b c)) :=
  checkedShard3 decode key W 13 rows_13 all_13 keys_13
end Erdos934.AbelianSix.ProofData.D6_C47

/- UNCOMPILED. 36 exact stored missing-shift witnesses. -/
namespace Erdos934.AbelianSix.ProofData.D6_C47
def rows_14 : List (RejectRow3 47) := [⟨15,16,0,0,6⟩,⟨15,17,0,0,6⟩,⟨15,18,0,0,2⟩,⟨15,19,0,0,2⟩,⟨15,20,0,0,10⟩,⟨15,21,0,0,10⟩,⟨15,22,0,0,2⟩,⟨15,23,0,0,2⟩,⟨16,17,0,0,4⟩,⟨16,18,0,0,6⟩,⟨16,19,0,0,4⟩,⟨16,20,0,0,9⟩,⟨16,21,0,0,6⟩,⟨16,22,0,0,4⟩,⟨16,23,0,0,11⟩,⟨17,18,0,0,6⟩,⟨17,19,0,0,4⟩,⟨17,20,0,0,9⟩,⟨17,21,0,0,6⟩,⟨17,22,0,0,4⟩,⟨17,23,0,0,12⟩,⟨18,19,0,0,2⟩,⟨18,20,0,0,17⟩,⟨18,21,0,0,13⟩,⟨18,22,0,0,2⟩,⟨18,23,0,0,2⟩,⟨19,20,0,0,2⟩,⟨19,21,0,0,1⟩,⟨19,22,0,0,1⟩,⟨19,23,0,0,2⟩,⟨20,21,0,0,3⟩,⟨20,22,0,0,4⟩,⟨20,23,0,0,2⟩,⟨21,22,0,0,16⟩,⟨21,23,0,0,6⟩,⟨22,23,0,0,7⟩]
private def rows_14_chunk_0 : List (RejectRow3 47) := [⟨15,16,0,0,6⟩,⟨15,17,0,0,6⟩,⟨15,18,0,0,2⟩,⟨15,19,0,0,2⟩,⟨15,20,0,0,10⟩,⟨15,21,0,0,10⟩,⟨15,22,0,0,2⟩,⟨15,23,0,0,2⟩,⟨16,17,0,0,4⟩,⟨16,18,0,0,6⟩,⟨16,19,0,0,4⟩,⟨16,20,0,0,9⟩,⟨16,21,0,0,6⟩,⟨16,22,0,0,4⟩,⟨16,23,0,0,11⟩,⟨17,18,0,0,6⟩,⟨17,19,0,0,4⟩,⟨17,20,0,0,9⟩,⟨17,21,0,0,6⟩,⟨17,22,0,0,4⟩,⟨17,23,0,0,12⟩,⟨18,19,0,0,2⟩,⟨18,20,0,0,17⟩,⟨18,21,0,0,13⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem all_14_fast_0 : rows_14_chunk_0.all (fastRow3 decode 14) = true := by rfl
private def rows_14_chunk_1 : List (RejectRow3 47) := [⟨18,22,0,0,2⟩,⟨18,23,0,0,2⟩,⟨19,20,0,0,2⟩,⟨19,21,0,0,1⟩,⟨19,22,0,0,1⟩,⟨19,23,0,0,2⟩,⟨20,21,0,0,3⟩,⟨20,22,0,0,4⟩,⟨20,23,0,0,2⟩,⟨21,22,0,0,16⟩,⟨21,23,0,0,6⟩,⟨22,23,0,0,7⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem all_14_fast_1 : rows_14_chunk_1.all (fastRow3 decode 14) = true := by rfl
theorem all_14 : rows_14.all (checkRow3 decode 14) = true := by
  apply fastRows3_sound
  change (rows_14_chunk_0 ++ rows_14_chunk_1).all (fastRow3 decode 14) = true
  simp only [List.all_append, all_14_fast_0, all_14_fast_1, Bool.true_and, Bool.and_true]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem keys_14 : rowKeys3 rows_14 = expected3 decode key W 14 := by decide
theorem rejected_14 : ∀ b c : Fin 47, Norm3 decode key 14 b c → (14,b,c) ∉ W → ¬ Covers (SignedK (decode ∘ tuple3 14 b c)) :=
  checkedShard3 decode key W 14 rows_14 all_14 keys_14
end Erdos934.AbelianSix.ProofData.D6_C47

/- UNCOMPILED. 28 exact stored missing-shift witnesses. -/
namespace Erdos934.AbelianSix.ProofData.D6_C47
def rows_15 : List (RejectRow3 47) := [⟨16,17,0,0,3⟩,⟨16,18,0,0,5⟩,⟨16,19,0,0,5⟩,⟨16,20,0,0,6⟩,⟨16,21,0,0,3⟩,⟨16,22,0,0,4⟩,⟨16,23,0,0,3⟩,⟨17,18,0,0,5⟩,⟨17,19,0,0,1⟩,⟨17,20,0,0,1⟩,⟨17,21,0,0,1⟩,⟨17,22,0,0,1⟩,⟨17,23,0,0,3⟩,⟨18,19,0,0,7⟩,⟨18,20,0,0,16⟩,⟨18,21,0,0,13⟩,⟨18,22,0,0,6⟩,⟨18,23,0,0,13⟩,⟨19,20,0,0,18⟩,⟨19,21,0,0,1⟩,⟨19,22,0,0,1⟩,⟨19,23,0,0,3⟩,⟨20,21,0,0,13⟩,⟨20,22,0,0,1⟩,⟨20,23,0,0,13⟩,⟨21,22,0,0,13⟩,⟨21,23,0,0,19⟩,⟨22,23,0,0,4⟩]
private def rows_15_chunk_0 : List (RejectRow3 47) := [⟨16,17,0,0,3⟩,⟨16,18,0,0,5⟩,⟨16,19,0,0,5⟩,⟨16,20,0,0,6⟩,⟨16,21,0,0,3⟩,⟨16,22,0,0,4⟩,⟨16,23,0,0,3⟩,⟨17,18,0,0,5⟩,⟨17,19,0,0,1⟩,⟨17,20,0,0,1⟩,⟨17,21,0,0,1⟩,⟨17,22,0,0,1⟩,⟨17,23,0,0,3⟩,⟨18,19,0,0,7⟩,⟨18,20,0,0,16⟩,⟨18,21,0,0,13⟩,⟨18,22,0,0,6⟩,⟨18,23,0,0,13⟩,⟨19,20,0,0,18⟩,⟨19,21,0,0,1⟩,⟨19,22,0,0,1⟩,⟨19,23,0,0,3⟩,⟨20,21,0,0,13⟩,⟨20,22,0,0,1⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem all_15_fast_0 : rows_15_chunk_0.all (fastRow3 decode 15) = true := by rfl
private def rows_15_chunk_1 : List (RejectRow3 47) := [⟨20,23,0,0,13⟩,⟨21,22,0,0,13⟩,⟨21,23,0,0,19⟩,⟨22,23,0,0,4⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem all_15_fast_1 : rows_15_chunk_1.all (fastRow3 decode 15) = true := by rfl
theorem all_15 : rows_15.all (checkRow3 decode 15) = true := by
  apply fastRows3_sound
  change (rows_15_chunk_0 ++ rows_15_chunk_1).all (fastRow3 decode 15) = true
  simp only [List.all_append, all_15_fast_0, all_15_fast_1, Bool.true_and, Bool.and_true]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem keys_15 : rowKeys3 rows_15 = expected3 decode key W 15 := by decide
theorem rejected_15 : ∀ b c : Fin 47, Norm3 decode key 15 b c → (15,b,c) ∉ W → ¬ Covers (SignedK (decode ∘ tuple3 15 b c)) :=
  checkedShard3 decode key W 15 rows_15 all_15 keys_15
end Erdos934.AbelianSix.ProofData.D6_C47

