import FastReject
import Erdos934Cert.D6_C46_Base
/- UNCOMPILED. 91 exact stored missing-shift witnesses. -/
namespace Erdos934.AbelianSix.ProofData.D6_C46
def rows_8 : List (RejectRow3 46) := [⟨9,10,0,0,3⟩,⟨9,11,0,0,4⟩,⟨9,12,0,0,2⟩,⟨9,13,0,0,2⟩,⟨9,14,0,0,4⟩,⟨9,15,0,0,3⟩,⟨9,16,0,0,2⟩,⟨9,17,0,0,2⟩,⟨9,18,0,0,3⟩,⟨9,19,0,0,4⟩,⟨9,20,0,0,5⟩,⟨9,21,0,0,2⟩,⟨9,22,0,0,3⟩,⟨10,11,0,0,4⟩,⟨10,12,0,0,1⟩,⟨10,13,0,0,1⟩,⟨10,14,0,0,1⟩,⟨10,15,0,0,4⟩,⟨10,16,0,0,1⟩,⟨10,17,0,0,3⟩,⟨10,18,0,0,1⟩,⟨10,19,0,0,4⟩,⟨10,20,0,0,1⟩,⟨10,21,0,0,1⟩,⟨10,22,0,0,1⟩,⟨11,12,0,0,2⟩,⟨11,13,0,0,1⟩,⟨11,14,0,0,1⟩,⟨11,15,0,0,2⟩,⟨11,16,0,0,1⟩,⟨11,17,0,0,7⟩,⟨11,18,0,0,4⟩,⟨11,19,0,0,1⟩,⟨11,20,0,0,13⟩,⟨11,21,0,0,1⟩,⟨11,22,0,0,1⟩,⟨12,13,0,0,2⟩,⟨12,14,0,0,1⟩,⟨12,15,0,0,2⟩,⟨12,16,0,0,1⟩,⟨12,17,0,0,2⟩,⟨12,18,0,0,1⟩,⟨12,19,0,0,2⟩,⟨12,20,0,0,1⟩,⟨12,21,0,0,2⟩,⟨12,22,0,0,1⟩,⟨13,14,0,0,4⟩,⟨13,15,0,0,4⟩,⟨13,16,0,0,1⟩,⟨13,17,0,0,2⟩,⟨13,18,0,0,1⟩,⟨13,19,0,0,1⟩,⟨13,20,0,0,9⟩,⟨13,21,0,0,1⟩,⟨13,22,0,0,4⟩,⟨14,15,0,0,3⟩,⟨14,16,0,0,1⟩,⟨14,17,0,0,19⟩,⟨14,18,0,0,1⟩,⟨14,19,0,0,1⟩,⟨14,20,0,0,1⟩,⟨14,21,0,0,23⟩,⟨14,22,0,0,1⟩,⟨15,16,0,0,2⟩,⟨15,17,0,0,3⟩,⟨15,18,0,0,4⟩,⟨15,19,0,0,2⟩,⟨15,20,0,0,9⟩,⟨15,21,0,0,3⟩,⟨15,22,0,0,3⟩,⟨16,17,0,0,2⟩,⟨16,18,0,0,1⟩,⟨16,19,0,0,1⟩,⟨16,20,0,0,1⟩,⟨16,21,0,0,2⟩,⟨16,22,0,0,1⟩,⟨17,18,0,0,5⟩,⟨17,19,0,0,5⟩,⟨17,20,0,0,7⟩,⟨17,21,0,0,2⟩,⟨17,22,0,0,11⟩,⟨18,19,0,0,4⟩,⟨18,20,0,0,1⟩,⟨18,21,0,0,6⟩,⟨18,22,0,0,1⟩,⟨19,20,0,0,5⟩,⟨19,21,0,0,1⟩,⟨19,22,0,0,1⟩,⟨20,21,0,0,11⟩,⟨20,22,0,0,1⟩,⟨21,22,0,0,15⟩]
private def rows_8_chunk_0 : List (RejectRow3 46) := [⟨9,10,0,0,3⟩,⟨9,11,0,0,4⟩,⟨9,12,0,0,2⟩,⟨9,13,0,0,2⟩,⟨9,14,0,0,4⟩,⟨9,15,0,0,3⟩,⟨9,16,0,0,2⟩,⟨9,17,0,0,2⟩,⟨9,18,0,0,3⟩,⟨9,19,0,0,4⟩,⟨9,20,0,0,5⟩,⟨9,21,0,0,2⟩,⟨9,22,0,0,3⟩,⟨10,11,0,0,4⟩,⟨10,12,0,0,1⟩,⟨10,13,0,0,1⟩,⟨10,14,0,0,1⟩,⟨10,15,0,0,4⟩,⟨10,16,0,0,1⟩,⟨10,17,0,0,3⟩,⟨10,18,0,0,1⟩,⟨10,19,0,0,4⟩,⟨10,20,0,0,1⟩,⟨10,21,0,0,1⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem all_8_fast_0 : rows_8_chunk_0.all (fastRow3 decode 8) = true := by rfl
private def rows_8_chunk_1 : List (RejectRow3 46) := [⟨10,22,0,0,1⟩,⟨11,12,0,0,2⟩,⟨11,13,0,0,1⟩,⟨11,14,0,0,1⟩,⟨11,15,0,0,2⟩,⟨11,16,0,0,1⟩,⟨11,17,0,0,7⟩,⟨11,18,0,0,4⟩,⟨11,19,0,0,1⟩,⟨11,20,0,0,13⟩,⟨11,21,0,0,1⟩,⟨11,22,0,0,1⟩,⟨12,13,0,0,2⟩,⟨12,14,0,0,1⟩,⟨12,15,0,0,2⟩,⟨12,16,0,0,1⟩,⟨12,17,0,0,2⟩,⟨12,18,0,0,1⟩,⟨12,19,0,0,2⟩,⟨12,20,0,0,1⟩,⟨12,21,0,0,2⟩,⟨12,22,0,0,1⟩,⟨13,14,0,0,4⟩,⟨13,15,0,0,4⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem all_8_fast_1 : rows_8_chunk_1.all (fastRow3 decode 8) = true := by rfl
private def rows_8_chunk_2 : List (RejectRow3 46) := [⟨13,16,0,0,1⟩,⟨13,17,0,0,2⟩,⟨13,18,0,0,1⟩,⟨13,19,0,0,1⟩,⟨13,20,0,0,9⟩,⟨13,21,0,0,1⟩,⟨13,22,0,0,4⟩,⟨14,15,0,0,3⟩,⟨14,16,0,0,1⟩,⟨14,17,0,0,19⟩,⟨14,18,0,0,1⟩,⟨14,19,0,0,1⟩,⟨14,20,0,0,1⟩,⟨14,21,0,0,23⟩,⟨14,22,0,0,1⟩,⟨15,16,0,0,2⟩,⟨15,17,0,0,3⟩,⟨15,18,0,0,4⟩,⟨15,19,0,0,2⟩,⟨15,20,0,0,9⟩,⟨15,21,0,0,3⟩,⟨15,22,0,0,3⟩,⟨16,17,0,0,2⟩,⟨16,18,0,0,1⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem all_8_fast_2 : rows_8_chunk_2.all (fastRow3 decode 8) = true := by rfl
private def rows_8_chunk_3 : List (RejectRow3 46) := [⟨16,19,0,0,1⟩,⟨16,20,0,0,1⟩,⟨16,21,0,0,2⟩,⟨16,22,0,0,1⟩,⟨17,18,0,0,5⟩,⟨17,19,0,0,5⟩,⟨17,20,0,0,7⟩,⟨17,21,0,0,2⟩,⟨17,22,0,0,11⟩,⟨18,19,0,0,4⟩,⟨18,20,0,0,1⟩,⟨18,21,0,0,6⟩,⟨18,22,0,0,1⟩,⟨19,20,0,0,5⟩,⟨19,21,0,0,1⟩,⟨19,22,0,0,1⟩,⟨20,21,0,0,11⟩,⟨20,22,0,0,1⟩,⟨21,22,0,0,15⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem all_8_fast_3 : rows_8_chunk_3.all (fastRow3 decode 8) = true := by rfl
theorem all_8 : rows_8.all (checkRow3 decode 8) = true := by
  apply fastRows3_sound
  change (rows_8_chunk_0 ++ rows_8_chunk_1 ++ rows_8_chunk_2 ++ rows_8_chunk_3).all (fastRow3 decode 8) = true
  simp only [List.all_append, all_8_fast_0, all_8_fast_1, all_8_fast_2, all_8_fast_3, Bool.true_and, Bool.and_true]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem keys_8 : rowKeys3 rows_8 = expected3 decode key W 8 := by decide
theorem rejected_8 : ∀ b c : Fin 46, Norm3 decode key 8 b c → (8,b,c) ∉ W → ¬ Covers (SignedK (decode ∘ tuple3 8 b c)) :=
  checkedShard3 decode key W 8 rows_8 all_8 keys_8
end Erdos934.AbelianSix.ProofData.D6_C46

/- UNCOMPILED. 78 exact stored missing-shift witnesses. -/
namespace Erdos934.AbelianSix.ProofData.D6_C46
def rows_9 : List (RejectRow3 46) := [⟨10,11,0,0,3⟩,⟨10,12,0,0,4⟩,⟨10,13,0,0,2⟩,⟨10,14,0,0,2⟩,⟨10,15,0,0,2⟩,⟨10,16,0,0,4⟩,⟨10,17,0,0,4⟩,⟨10,18,0,0,2⟩,⟨10,19,0,0,2⟩,⟨10,20,0,0,4⟩,⟨10,21,0,0,14⟩,⟨10,22,0,0,16⟩,⟨11,12,0,0,4⟩,⟨11,13,0,0,1⟩,⟨11,14,0,0,1⟩,⟨11,15,0,0,1⟩,⟨11,16,0,0,1⟩,⟨11,17,0,0,4⟩,⟨11,18,0,0,3⟩,⟨11,19,0,0,3⟩,⟨11,20,0,0,1⟩,⟨11,21,0,0,6⟩,⟨11,22,0,0,1⟩,⟨12,13,0,0,2⟩,⟨12,14,0,0,1⟩,⟨12,15,0,0,1⟩,⟨12,16,0,0,1⟩,⟨12,17,0,0,2⟩,⟨12,18,0,0,2⟩,⟨12,19,0,0,4⟩,⟨12,20,0,0,4⟩,⟨12,21,0,0,1⟩,⟨12,22,0,0,5⟩,⟨13,14,0,0,2⟩,⟨13,15,0,0,1⟩,⟨13,16,0,0,1⟩,⟨13,17,0,0,2⟩,⟨13,18,0,0,2⟩,⟨13,19,0,0,2⟩,⟨13,20,0,0,1⟩,⟨13,21,0,0,2⟩,⟨13,22,0,0,1⟩,⟨14,15,0,0,2⟩,⟨14,16,0,0,1⟩,⟨14,17,0,0,2⟩,⟨14,18,0,0,2⟩,⟨14,19,0,0,2⟩,⟨14,20,0,0,1⟩,⟨14,21,0,0,1⟩,⟨14,22,0,0,3⟩,⟨15,16,0,0,4⟩,⟨15,17,0,0,4⟩,⟨15,18,0,0,2⟩,⟨15,19,0,0,2⟩,⟨15,20,0,0,1⟩,⟨15,21,0,0,2⟩,⟨15,22,0,0,1⟩,⟨16,17,0,0,6⟩,⟨16,18,0,0,4⟩,⟨16,19,0,0,4⟩,⟨16,20,0,0,22⟩,⟨16,21,0,0,1⟩,⟨16,22,0,0,10⟩,⟨17,18,0,0,4⟩,⟨17,19,0,0,4⟩,⟨17,20,0,0,4⟩,⟨17,21,0,0,2⟩,⟨17,22,0,0,10⟩,⟨18,19,0,0,2⟩,⟨18,20,0,0,4⟩,⟨18,21,0,0,8⟩,⟨18,22,0,0,8⟩,⟨19,20,0,0,4⟩,⟨19,21,0,0,14⟩,⟨19,22,0,0,16⟩,⟨20,21,0,0,22⟩,⟨20,22,0,0,1⟩,⟨21,22,0,0,14⟩]
private def rows_9_chunk_0 : List (RejectRow3 46) := [⟨10,11,0,0,3⟩,⟨10,12,0,0,4⟩,⟨10,13,0,0,2⟩,⟨10,14,0,0,2⟩,⟨10,15,0,0,2⟩,⟨10,16,0,0,4⟩,⟨10,17,0,0,4⟩,⟨10,18,0,0,2⟩,⟨10,19,0,0,2⟩,⟨10,20,0,0,4⟩,⟨10,21,0,0,14⟩,⟨10,22,0,0,16⟩,⟨11,12,0,0,4⟩,⟨11,13,0,0,1⟩,⟨11,14,0,0,1⟩,⟨11,15,0,0,1⟩,⟨11,16,0,0,1⟩,⟨11,17,0,0,4⟩,⟨11,18,0,0,3⟩,⟨11,19,0,0,3⟩,⟨11,20,0,0,1⟩,⟨11,21,0,0,6⟩,⟨11,22,0,0,1⟩,⟨12,13,0,0,2⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem all_9_fast_0 : rows_9_chunk_0.all (fastRow3 decode 9) = true := by rfl
private def rows_9_chunk_1 : List (RejectRow3 46) := [⟨12,14,0,0,1⟩,⟨12,15,0,0,1⟩,⟨12,16,0,0,1⟩,⟨12,17,0,0,2⟩,⟨12,18,0,0,2⟩,⟨12,19,0,0,4⟩,⟨12,20,0,0,4⟩,⟨12,21,0,0,1⟩,⟨12,22,0,0,5⟩,⟨13,14,0,0,2⟩,⟨13,15,0,0,1⟩,⟨13,16,0,0,1⟩,⟨13,17,0,0,2⟩,⟨13,18,0,0,2⟩,⟨13,19,0,0,2⟩,⟨13,20,0,0,1⟩,⟨13,21,0,0,2⟩,⟨13,22,0,0,1⟩,⟨14,15,0,0,2⟩,⟨14,16,0,0,1⟩,⟨14,17,0,0,2⟩,⟨14,18,0,0,2⟩,⟨14,19,0,0,2⟩,⟨14,20,0,0,1⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem all_9_fast_1 : rows_9_chunk_1.all (fastRow3 decode 9) = true := by rfl
private def rows_9_chunk_2 : List (RejectRow3 46) := [⟨14,21,0,0,1⟩,⟨14,22,0,0,3⟩,⟨15,16,0,0,4⟩,⟨15,17,0,0,4⟩,⟨15,18,0,0,2⟩,⟨15,19,0,0,2⟩,⟨15,20,0,0,1⟩,⟨15,21,0,0,2⟩,⟨15,22,0,0,1⟩,⟨16,17,0,0,6⟩,⟨16,18,0,0,4⟩,⟨16,19,0,0,4⟩,⟨16,20,0,0,22⟩,⟨16,21,0,0,1⟩,⟨16,22,0,0,10⟩,⟨17,18,0,0,4⟩,⟨17,19,0,0,4⟩,⟨17,20,0,0,4⟩,⟨17,21,0,0,2⟩,⟨17,22,0,0,10⟩,⟨18,19,0,0,2⟩,⟨18,20,0,0,4⟩,⟨18,21,0,0,8⟩,⟨18,22,0,0,8⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem all_9_fast_2 : rows_9_chunk_2.all (fastRow3 decode 9) = true := by rfl
private def rows_9_chunk_3 : List (RejectRow3 46) := [⟨19,20,0,0,4⟩,⟨19,21,0,0,14⟩,⟨19,22,0,0,16⟩,⟨20,21,0,0,22⟩,⟨20,22,0,0,1⟩,⟨21,22,0,0,14⟩]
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
theorem rejected_9 : ∀ b c : Fin 46, Norm3 decode key 9 b c → (9,b,c) ∉ W → ¬ Covers (SignedK (decode ∘ tuple3 9 b c)) :=
  checkedShard3 decode key W 9 rows_9 all_9 keys_9
end Erdos934.AbelianSix.ProofData.D6_C46

/- UNCOMPILED. 66 exact stored missing-shift witnesses. -/
namespace Erdos934.AbelianSix.ProofData.D6_C46
def rows_10 : List (RejectRow3 46) := [⟨11,12,0,0,3⟩,⟨11,13,0,0,4⟩,⟨11,14,0,0,2⟩,⟨11,15,0,0,2⟩,⟨11,16,0,0,2⟩,⟨11,17,0,0,5⟩,⟨11,18,0,0,4⟩,⟨11,19,0,0,3⟩,⟨11,20,0,0,2⟩,⟨11,21,0,0,2⟩,⟨11,22,0,0,5⟩,⟨12,13,0,0,4⟩,⟨12,14,0,0,1⟩,⟨12,15,0,0,1⟩,⟨12,16,0,0,1⟩,⟨12,17,0,0,1⟩,⟨12,18,0,0,1⟩,⟨12,19,0,0,4⟩,⟨12,20,0,0,1⟩,⟨12,21,0,0,7⟩,⟨12,22,0,0,1⟩,⟨13,14,0,0,2⟩,⟨13,15,0,0,1⟩,⟨13,16,0,0,1⟩,⟨13,17,0,0,1⟩,⟨13,18,0,0,1⟩,⟨13,19,0,0,5⟩,⟨13,20,0,0,1⟩,⟨13,21,0,0,9⟩,⟨13,22,0,0,5⟩,⟨14,15,0,0,2⟩,⟨14,16,0,0,1⟩,⟨14,17,0,0,1⟩,⟨14,18,0,0,1⟩,⟨14,19,0,0,11⟩,⟨14,20,0,0,1⟩,⟨14,21,0,0,2⟩,⟨14,22,0,0,1⟩,⟨15,16,0,0,2⟩,⟨15,17,0,0,1⟩,⟨15,18,0,0,1⟩,⟨15,19,0,0,3⟩,⟨15,20,0,0,2⟩,⟨15,21,0,0,2⟩,⟨15,22,0,0,13⟩,⟨16,17,0,0,5⟩,⟨16,18,0,0,1⟩,⟨16,19,0,0,5⟩,⟨16,20,0,0,1⟩,⟨16,21,0,0,2⟩,⟨16,22,0,0,1⟩,⟨17,18,0,0,4⟩,⟨17,19,0,0,4⟩,⟨17,20,0,0,5⟩,⟨17,21,0,0,13⟩,⟨17,22,0,0,1⟩,⟨18,19,0,0,3⟩,⟨18,20,0,0,1⟩,⟨18,21,0,0,9⟩,⟨18,22,0,0,1⟩,⟨19,20,0,0,5⟩,⟨19,21,0,0,3⟩,⟨19,22,0,0,6⟩,⟨20,21,0,0,2⟩,⟨20,22,0,0,1⟩,⟨21,22,0,0,17⟩]
private def rows_10_chunk_0 : List (RejectRow3 46) := [⟨11,12,0,0,3⟩,⟨11,13,0,0,4⟩,⟨11,14,0,0,2⟩,⟨11,15,0,0,2⟩,⟨11,16,0,0,2⟩,⟨11,17,0,0,5⟩,⟨11,18,0,0,4⟩,⟨11,19,0,0,3⟩,⟨11,20,0,0,2⟩,⟨11,21,0,0,2⟩,⟨11,22,0,0,5⟩,⟨12,13,0,0,4⟩,⟨12,14,0,0,1⟩,⟨12,15,0,0,1⟩,⟨12,16,0,0,1⟩,⟨12,17,0,0,1⟩,⟨12,18,0,0,1⟩,⟨12,19,0,0,4⟩,⟨12,20,0,0,1⟩,⟨12,21,0,0,7⟩,⟨12,22,0,0,1⟩,⟨13,14,0,0,2⟩,⟨13,15,0,0,1⟩,⟨13,16,0,0,1⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem all_10_fast_0 : rows_10_chunk_0.all (fastRow3 decode 10) = true := by rfl
private def rows_10_chunk_1 : List (RejectRow3 46) := [⟨13,17,0,0,1⟩,⟨13,18,0,0,1⟩,⟨13,19,0,0,5⟩,⟨13,20,0,0,1⟩,⟨13,21,0,0,9⟩,⟨13,22,0,0,5⟩,⟨14,15,0,0,2⟩,⟨14,16,0,0,1⟩,⟨14,17,0,0,1⟩,⟨14,18,0,0,1⟩,⟨14,19,0,0,11⟩,⟨14,20,0,0,1⟩,⟨14,21,0,0,2⟩,⟨14,22,0,0,1⟩,⟨15,16,0,0,2⟩,⟨15,17,0,0,1⟩,⟨15,18,0,0,1⟩,⟨15,19,0,0,3⟩,⟨15,20,0,0,2⟩,⟨15,21,0,0,2⟩,⟨15,22,0,0,13⟩,⟨16,17,0,0,5⟩,⟨16,18,0,0,1⟩,⟨16,19,0,0,5⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem all_10_fast_1 : rows_10_chunk_1.all (fastRow3 decode 10) = true := by rfl
private def rows_10_chunk_2 : List (RejectRow3 46) := [⟨16,20,0,0,1⟩,⟨16,21,0,0,2⟩,⟨16,22,0,0,1⟩,⟨17,18,0,0,4⟩,⟨17,19,0,0,4⟩,⟨17,20,0,0,5⟩,⟨17,21,0,0,13⟩,⟨17,22,0,0,1⟩,⟨18,19,0,0,3⟩,⟨18,20,0,0,1⟩,⟨18,21,0,0,9⟩,⟨18,22,0,0,1⟩,⟨19,20,0,0,5⟩,⟨19,21,0,0,3⟩,⟨19,22,0,0,6⟩,⟨20,21,0,0,2⟩,⟨20,22,0,0,1⟩,⟨21,22,0,0,17⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem all_10_fast_2 : rows_10_chunk_2.all (fastRow3 decode 10) = true := by rfl
theorem all_10 : rows_10.all (checkRow3 decode 10) = true := by
  apply fastRows3_sound
  change (rows_10_chunk_0 ++ rows_10_chunk_1 ++ rows_10_chunk_2).all (fastRow3 decode 10) = true
  simp only [List.all_append, all_10_fast_0, all_10_fast_1, all_10_fast_2, Bool.true_and, Bool.and_true]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem keys_10 : rowKeys3 rows_10 = expected3 decode key W 10 := by decide
theorem rejected_10 : ∀ b c : Fin 46, Norm3 decode key 10 b c → (10,b,c) ∉ W → ¬ Covers (SignedK (decode ∘ tuple3 10 b c)) :=
  checkedShard3 decode key W 10 rows_10 all_10 keys_10
end Erdos934.AbelianSix.ProofData.D6_C46

/- UNCOMPILED. 55 exact stored missing-shift witnesses. -/
namespace Erdos934.AbelianSix.ProofData.D6_C46
def rows_11 : List (RejectRow3 46) := [⟨12,13,0,0,3⟩,⟨12,14,0,0,4⟩,⟨12,15,0,0,2⟩,⟨12,16,0,0,2⟩,⟨12,17,0,0,2⟩,⟨12,18,0,0,2⟩,⟨12,19,0,0,2⟩,⟨12,20,0,0,7⟩,⟨12,21,0,0,5⟩,⟨12,22,0,0,3⟩,⟨13,14,0,0,4⟩,⟨13,15,0,0,1⟩,⟨13,16,0,0,1⟩,⟨13,17,0,0,3⟩,⟨13,18,0,0,3⟩,⟨13,19,0,0,1⟩,⟨13,20,0,0,1⟩,⟨13,21,0,0,5⟩,⟨13,22,0,0,1⟩,⟨14,15,0,0,2⟩,⟨14,16,0,0,1⟩,⟨14,17,0,0,2⟩,⟨14,18,0,0,2⟩,⟨14,19,0,0,1⟩,⟨14,20,0,0,16⟩,⟨14,21,0,0,2⟩,⟨14,22,0,0,4⟩,⟨15,16,0,0,2⟩,⟨15,17,0,0,8⟩,⟨15,18,0,0,12⟩,⟨15,19,0,0,2⟩,⟨15,20,0,0,1⟩,⟨15,21,0,0,2⟩,⟨15,22,0,0,1⟩,⟨16,17,0,0,4⟩,⟨16,18,0,0,15⟩,⟨16,19,0,0,1⟩,⟨16,20,0,0,12⟩,⟨16,21,0,0,12⟩,⟨16,22,0,0,1⟩,⟨17,18,0,0,2⟩,⟨17,19,0,0,4⟩,⟨17,20,0,0,10⟩,⟨17,21,0,0,2⟩,⟨17,22,0,0,3⟩,⟨18,19,0,0,14⟩,⟨18,20,0,0,12⟩,⟨18,21,0,0,2⟩,⟨18,22,0,0,3⟩,⟨19,20,0,0,14⟩,⟨19,21,0,0,12⟩,⟨19,22,0,0,1⟩,⟨20,21,0,0,8⟩,⟨20,22,0,0,1⟩,⟨21,22,0,0,5⟩]
private def rows_11_chunk_0 : List (RejectRow3 46) := [⟨12,13,0,0,3⟩,⟨12,14,0,0,4⟩,⟨12,15,0,0,2⟩,⟨12,16,0,0,2⟩,⟨12,17,0,0,2⟩,⟨12,18,0,0,2⟩,⟨12,19,0,0,2⟩,⟨12,20,0,0,7⟩,⟨12,21,0,0,5⟩,⟨12,22,0,0,3⟩,⟨13,14,0,0,4⟩,⟨13,15,0,0,1⟩,⟨13,16,0,0,1⟩,⟨13,17,0,0,3⟩,⟨13,18,0,0,3⟩,⟨13,19,0,0,1⟩,⟨13,20,0,0,1⟩,⟨13,21,0,0,5⟩,⟨13,22,0,0,1⟩,⟨14,15,0,0,2⟩,⟨14,16,0,0,1⟩,⟨14,17,0,0,2⟩,⟨14,18,0,0,2⟩,⟨14,19,0,0,1⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem all_11_fast_0 : rows_11_chunk_0.all (fastRow3 decode 11) = true := by rfl
private def rows_11_chunk_1 : List (RejectRow3 46) := [⟨14,20,0,0,16⟩,⟨14,21,0,0,2⟩,⟨14,22,0,0,4⟩,⟨15,16,0,0,2⟩,⟨15,17,0,0,8⟩,⟨15,18,0,0,12⟩,⟨15,19,0,0,2⟩,⟨15,20,0,0,1⟩,⟨15,21,0,0,2⟩,⟨15,22,0,0,1⟩,⟨16,17,0,0,4⟩,⟨16,18,0,0,15⟩,⟨16,19,0,0,1⟩,⟨16,20,0,0,12⟩,⟨16,21,0,0,12⟩,⟨16,22,0,0,1⟩,⟨17,18,0,0,2⟩,⟨17,19,0,0,4⟩,⟨17,20,0,0,10⟩,⟨17,21,0,0,2⟩,⟨17,22,0,0,3⟩,⟨18,19,0,0,14⟩,⟨18,20,0,0,12⟩,⟨18,21,0,0,2⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem all_11_fast_1 : rows_11_chunk_1.all (fastRow3 decode 11) = true := by rfl
private def rows_11_chunk_2 : List (RejectRow3 46) := [⟨18,22,0,0,3⟩,⟨19,20,0,0,14⟩,⟨19,21,0,0,12⟩,⟨19,22,0,0,1⟩,⟨20,21,0,0,8⟩,⟨20,22,0,0,1⟩,⟨21,22,0,0,5⟩]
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
theorem rejected_11 : ∀ b c : Fin 46, Norm3 decode key 11 b c → (11,b,c) ∉ W → ¬ Covers (SignedK (decode ∘ tuple3 11 b c)) :=
  checkedShard3 decode key W 11 rows_11 all_11 keys_11
end Erdos934.AbelianSix.ProofData.D6_C46

/- UNCOMPILED. 45 exact stored missing-shift witnesses. -/
namespace Erdos934.AbelianSix.ProofData.D6_C46
def rows_12 : List (RejectRow3 46) := [⟨13,14,0,0,3⟩,⟨13,15,0,0,5⟩,⟨13,16,0,0,7⟩,⟨13,17,0,0,2⟩,⟨13,18,0,0,23⟩,⟨13,19,0,0,16⟩,⟨13,20,0,0,3⟩,⟨13,21,0,0,2⟩,⟨13,22,0,0,4⟩,⟨14,15,0,0,21⟩,⟨14,16,0,0,1⟩,⟨14,17,0,0,1⟩,⟨14,18,0,0,1⟩,⟨14,19,0,0,9⟩,⟨14,20,0,0,1⟩,⟨14,21,0,0,15⟩,⟨14,22,0,0,1⟩,⟨15,16,0,0,5⟩,⟨15,17,0,0,1⟩,⟨15,18,0,0,5⟩,⟨15,19,0,0,1⟩,⟨15,20,0,0,13⟩,⟨15,21,0,0,5⟩,⟨15,22,0,0,1⟩,⟨16,17,0,0,3⟩,⟨16,18,0,0,1⟩,⟨16,19,0,0,13⟩,⟨16,20,0,0,1⟩,⟨16,21,0,0,11⟩,⟨16,22,0,0,1⟩,⟨17,18,0,0,3⟩,⟨17,19,0,0,1⟩,⟨17,20,0,0,1⟩,⟨17,21,0,0,2⟩,⟨17,22,0,0,1⟩,⟨18,19,0,0,14⟩,⟨18,20,0,0,1⟩,⟨18,21,0,0,11⟩,⟨18,22,0,0,1⟩,⟨19,20,0,0,9⟩,⟨19,21,0,0,11⟩,⟨19,22,0,0,1⟩,⟨20,21,0,0,15⟩,⟨20,22,0,0,1⟩,⟨21,22,0,0,5⟩]
private def rows_12_chunk_0 : List (RejectRow3 46) := [⟨13,14,0,0,3⟩,⟨13,15,0,0,5⟩,⟨13,16,0,0,7⟩,⟨13,17,0,0,2⟩,⟨13,18,0,0,23⟩,⟨13,19,0,0,16⟩,⟨13,20,0,0,3⟩,⟨13,21,0,0,2⟩,⟨13,22,0,0,4⟩,⟨14,15,0,0,21⟩,⟨14,16,0,0,1⟩,⟨14,17,0,0,1⟩,⟨14,18,0,0,1⟩,⟨14,19,0,0,9⟩,⟨14,20,0,0,1⟩,⟨14,21,0,0,15⟩,⟨14,22,0,0,1⟩,⟨15,16,0,0,5⟩,⟨15,17,0,0,1⟩,⟨15,18,0,0,5⟩,⟨15,19,0,0,1⟩,⟨15,20,0,0,13⟩,⟨15,21,0,0,5⟩,⟨15,22,0,0,1⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem all_12_fast_0 : rows_12_chunk_0.all (fastRow3 decode 12) = true := by rfl
private def rows_12_chunk_1 : List (RejectRow3 46) := [⟨16,17,0,0,3⟩,⟨16,18,0,0,1⟩,⟨16,19,0,0,13⟩,⟨16,20,0,0,1⟩,⟨16,21,0,0,11⟩,⟨16,22,0,0,1⟩,⟨17,18,0,0,3⟩,⟨17,19,0,0,1⟩,⟨17,20,0,0,1⟩,⟨17,21,0,0,2⟩,⟨17,22,0,0,1⟩,⟨18,19,0,0,14⟩,⟨18,20,0,0,1⟩,⟨18,21,0,0,11⟩,⟨18,22,0,0,1⟩,⟨19,20,0,0,9⟩,⟨19,21,0,0,11⟩,⟨19,22,0,0,1⟩,⟨20,21,0,0,15⟩,⟨20,22,0,0,1⟩,⟨21,22,0,0,5⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem all_12_fast_1 : rows_12_chunk_1.all (fastRow3 decode 12) = true := by rfl
theorem all_12 : rows_12.all (checkRow3 decode 12) = true := by
  apply fastRows3_sound
  change (rows_12_chunk_0 ++ rows_12_chunk_1).all (fastRow3 decode 12) = true
  simp only [List.all_append, all_12_fast_0, all_12_fast_1, Bool.true_and, Bool.and_true]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem keys_12 : rowKeys3 rows_12 = expected3 decode key W 12 := by decide
theorem rejected_12 : ∀ b c : Fin 46, Norm3 decode key 12 b c → (12,b,c) ∉ W → ¬ Covers (SignedK (decode ∘ tuple3 12 b c)) :=
  checkedShard3 decode key W 12 rows_12 all_12 keys_12
end Erdos934.AbelianSix.ProofData.D6_C46

/- UNCOMPILED. 36 exact stored missing-shift witnesses. -/
namespace Erdos934.AbelianSix.ProofData.D6_C46
def rows_13 : List (RejectRow3 46) := [⟨14,15,0,0,8⟩,⟨14,16,0,0,8⟩,⟨14,17,0,0,8⟩,⟨14,18,0,0,11⟩,⟨14,19,0,0,2⟩,⟨14,20,0,0,2⟩,⟨14,21,0,0,3⟩,⟨14,22,0,0,16⟩,⟨15,16,0,0,6⟩,⟨15,17,0,0,6⟩,⟨15,18,0,0,1⟩,⟨15,19,0,0,10⟩,⟨15,20,0,0,1⟩,⟨15,21,0,0,14⟩,⟨15,22,0,0,1⟩,⟨16,17,0,0,2⟩,⟨16,18,0,0,6⟩,⟨16,19,0,0,9⟩,⟨16,20,0,0,2⟩,⟨16,21,0,0,2⟩,⟨16,22,0,0,12⟩,⟨17,18,0,0,6⟩,⟨17,19,0,0,18⟩,⟨17,20,0,0,2⟩,⟨17,21,0,0,2⟩,⟨17,22,0,0,10⟩,⟨18,19,0,0,11⟩,⟨18,20,0,0,1⟩,⟨18,21,0,0,11⟩,⟨18,22,0,0,1⟩,⟨19,20,0,0,2⟩,⟨19,21,0,0,3⟩,⟨19,22,0,0,12⟩,⟨20,21,0,0,2⟩,⟨20,22,0,0,1⟩,⟨21,22,0,0,6⟩]
private def rows_13_chunk_0 : List (RejectRow3 46) := [⟨14,15,0,0,8⟩,⟨14,16,0,0,8⟩,⟨14,17,0,0,8⟩,⟨14,18,0,0,11⟩,⟨14,19,0,0,2⟩,⟨14,20,0,0,2⟩,⟨14,21,0,0,3⟩,⟨14,22,0,0,16⟩,⟨15,16,0,0,6⟩,⟨15,17,0,0,6⟩,⟨15,18,0,0,1⟩,⟨15,19,0,0,10⟩,⟨15,20,0,0,1⟩,⟨15,21,0,0,14⟩,⟨15,22,0,0,1⟩,⟨16,17,0,0,2⟩,⟨16,18,0,0,6⟩,⟨16,19,0,0,9⟩,⟨16,20,0,0,2⟩,⟨16,21,0,0,2⟩,⟨16,22,0,0,12⟩,⟨17,18,0,0,6⟩,⟨17,19,0,0,18⟩,⟨17,20,0,0,2⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem all_13_fast_0 : rows_13_chunk_0.all (fastRow3 decode 13) = true := by rfl
private def rows_13_chunk_1 : List (RejectRow3 46) := [⟨17,21,0,0,2⟩,⟨17,22,0,0,10⟩,⟨18,19,0,0,11⟩,⟨18,20,0,0,1⟩,⟨18,21,0,0,11⟩,⟨18,22,0,0,1⟩,⟨19,20,0,0,2⟩,⟨19,21,0,0,3⟩,⟨19,22,0,0,12⟩,⟨20,21,0,0,2⟩,⟨20,22,0,0,1⟩,⟨21,22,0,0,6⟩]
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
theorem rejected_13 : ∀ b c : Fin 46, Norm3 decode key 13 b c → (13,b,c) ∉ W → ¬ Covers (SignedK (decode ∘ tuple3 13 b c)) :=
  checkedShard3 decode key W 13 rows_13 all_13 keys_13
end Erdos934.AbelianSix.ProofData.D6_C46

/- UNCOMPILED. 28 exact stored missing-shift witnesses. -/
namespace Erdos934.AbelianSix.ProofData.D6_C46
def rows_14 : List (RejectRow3 46) := [⟨15,16,0,0,5⟩,⟨15,17,0,0,5⟩,⟨15,18,0,0,5⟩,⟨15,19,0,0,7⟩,⟨15,20,0,0,7⟩,⟨15,21,0,0,5⟩,⟨15,22,0,0,11⟩,⟨16,17,0,0,5⟩,⟨16,18,0,0,1⟩,⟨16,19,0,0,7⟩,⟨16,20,0,0,1⟩,⟨16,21,0,0,1⟩,⟨16,22,0,0,1⟩,⟨17,18,0,0,5⟩,⟨17,19,0,0,7⟩,⟨17,20,0,0,7⟩,⟨17,21,0,0,5⟩,⟨17,22,0,0,13⟩,⟨18,19,0,0,2⟩,⟨18,20,0,0,1⟩,⟨18,21,0,0,1⟩,⟨18,22,0,0,1⟩,⟨19,20,0,0,3⟩,⟨19,21,0,0,15⟩,⟨19,22,0,0,7⟩,⟨20,21,0,0,16⟩,⟨20,22,0,0,1⟩,⟨21,22,0,0,5⟩]
private def rows_14_chunk_0 : List (RejectRow3 46) := [⟨15,16,0,0,5⟩,⟨15,17,0,0,5⟩,⟨15,18,0,0,5⟩,⟨15,19,0,0,7⟩,⟨15,20,0,0,7⟩,⟨15,21,0,0,5⟩,⟨15,22,0,0,11⟩,⟨16,17,0,0,5⟩,⟨16,18,0,0,1⟩,⟨16,19,0,0,7⟩,⟨16,20,0,0,1⟩,⟨16,21,0,0,1⟩,⟨16,22,0,0,1⟩,⟨17,18,0,0,5⟩,⟨17,19,0,0,7⟩,⟨17,20,0,0,7⟩,⟨17,21,0,0,5⟩,⟨17,22,0,0,13⟩,⟨18,19,0,0,2⟩,⟨18,20,0,0,1⟩,⟨18,21,0,0,1⟩,⟨18,22,0,0,1⟩,⟨19,20,0,0,3⟩,⟨19,21,0,0,15⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem all_14_fast_0 : rows_14_chunk_0.all (fastRow3 decode 14) = true := by rfl
private def rows_14_chunk_1 : List (RejectRow3 46) := [⟨19,22,0,0,7⟩,⟨20,21,0,0,16⟩,⟨20,22,0,0,1⟩,⟨21,22,0,0,5⟩]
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
theorem rejected_14 : ∀ b c : Fin 46, Norm3 decode key 14 b c → (14,b,c) ∉ W → ¬ Covers (SignedK (decode ∘ tuple3 14 b c)) :=
  checkedShard3 decode key W 14 rows_14 all_14 keys_14
end Erdos934.AbelianSix.ProofData.D6_C46

