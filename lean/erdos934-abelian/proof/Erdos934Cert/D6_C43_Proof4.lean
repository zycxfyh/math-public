import FastReject
import Erdos934Cert.D6_C43_Base
/- UNCOMPILED. 66 exact stored missing-shift witnesses. -/
namespace Erdos934.AbelianSix.ProofData.D6_C43
def rows_9 : List (RejectRow3 43) := [⟨10,11,0,0,3⟩,⟨10,12,0,0,4⟩,⟨10,13,0,0,2⟩,⟨10,14,0,0,2⟩,⟨10,15,0,0,2⟩,⟨10,16,0,0,4⟩,⟨10,17,0,0,3⟩,⟨10,18,0,0,3⟩,⟨10,19,0,0,2⟩,⟨10,20,0,0,7⟩,⟨10,21,0,0,5⟩,⟨11,12,0,0,4⟩,⟨11,13,0,0,1⟩,⟨11,14,0,0,1⟩,⟨11,15,0,0,1⟩,⟨11,16,0,0,1⟩,⟨11,17,0,0,4⟩,⟨11,18,0,0,1⟩,⟨11,19,0,0,3⟩,⟨11,20,0,0,1⟩,⟨11,21,0,0,5⟩,⟨12,13,0,0,2⟩,⟨12,14,0,0,1⟩,⟨12,15,0,0,1⟩,⟨12,16,0,0,1⟩,⟨12,17,0,0,2⟩,⟨12,18,0,0,1⟩,⟨12,19,0,0,8⟩,⟨12,20,0,0,4⟩,⟨12,21,0,0,2⟩,⟨13,14,0,0,2⟩,⟨13,15,0,0,1⟩,⟨13,16,0,0,1⟩,⟨13,17,0,0,2⟩,⟨13,18,0,0,1⟩,⟨13,19,0,0,7⟩,⟨13,20,0,0,15⟩,⟨13,21,0,0,2⟩,⟨14,15,0,0,2⟩,⟨14,16,0,0,1⟩,⟨14,17,0,0,2⟩,⟨14,18,0,0,1⟩,⟨14,19,0,0,2⟩,⟨14,20,0,0,1⟩,⟨14,21,0,1,19⟩,⟨15,16,0,0,5⟩,⟨15,17,0,0,5⟩,⟨15,18,0,0,5⟩,⟨15,19,0,0,2⟩,⟨15,20,0,0,7⟩,⟨15,21,0,0,5⟩,⟨16,17,0,0,3⟩,⟨16,18,0,0,1⟩,⟨16,19,0,0,13⟩,⟨16,20,0,0,1⟩,⟨16,21,0,0,17⟩,⟨17,18,0,0,3⟩,⟨17,19,0,0,3⟩,⟨17,20,0,0,4⟩,⟨17,21,0,0,2⟩,⟨18,19,0,0,11⟩,⟨18,20,0,0,1⟩,⟨18,21,0,0,11⟩,⟨19,20,0,0,7⟩,⟨19,21,0,0,17⟩,⟨20,21,0,0,15⟩]
private def rows_9_chunk_0 : List (RejectRow3 43) := [⟨10,11,0,0,3⟩,⟨10,12,0,0,4⟩,⟨10,13,0,0,2⟩,⟨10,14,0,0,2⟩,⟨10,15,0,0,2⟩,⟨10,16,0,0,4⟩,⟨10,17,0,0,3⟩,⟨10,18,0,0,3⟩,⟨10,19,0,0,2⟩,⟨10,20,0,0,7⟩,⟨10,21,0,0,5⟩,⟨11,12,0,0,4⟩,⟨11,13,0,0,1⟩,⟨11,14,0,0,1⟩,⟨11,15,0,0,1⟩,⟨11,16,0,0,1⟩,⟨11,17,0,0,4⟩,⟨11,18,0,0,1⟩,⟨11,19,0,0,3⟩,⟨11,20,0,0,1⟩,⟨11,21,0,0,5⟩,⟨12,13,0,0,2⟩,⟨12,14,0,0,1⟩,⟨12,15,0,0,1⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem all_9_fast_0 : rows_9_chunk_0.all (fastRow3 decode 9) = true := by rfl
private def rows_9_chunk_1 : List (RejectRow3 43) := [⟨12,16,0,0,1⟩,⟨12,17,0,0,2⟩,⟨12,18,0,0,1⟩,⟨12,19,0,0,8⟩,⟨12,20,0,0,4⟩,⟨12,21,0,0,2⟩,⟨13,14,0,0,2⟩,⟨13,15,0,0,1⟩,⟨13,16,0,0,1⟩,⟨13,17,0,0,2⟩,⟨13,18,0,0,1⟩,⟨13,19,0,0,7⟩,⟨13,20,0,0,15⟩,⟨13,21,0,0,2⟩,⟨14,15,0,0,2⟩,⟨14,16,0,0,1⟩,⟨14,17,0,0,2⟩,⟨14,18,0,0,1⟩,⟨14,19,0,0,2⟩,⟨14,20,0,0,1⟩,⟨14,21,0,1,19⟩,⟨15,16,0,0,5⟩,⟨15,17,0,0,5⟩,⟨15,18,0,0,5⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem all_9_fast_1 : rows_9_chunk_1.all (fastRow3 decode 9) = true := by rfl
private def rows_9_chunk_2 : List (RejectRow3 43) := [⟨15,19,0,0,2⟩,⟨15,20,0,0,7⟩,⟨15,21,0,0,5⟩,⟨16,17,0,0,3⟩,⟨16,18,0,0,1⟩,⟨16,19,0,0,13⟩,⟨16,20,0,0,1⟩,⟨16,21,0,0,17⟩,⟨17,18,0,0,3⟩,⟨17,19,0,0,3⟩,⟨17,20,0,0,4⟩,⟨17,21,0,0,2⟩,⟨18,19,0,0,11⟩,⟨18,20,0,0,1⟩,⟨18,21,0,0,11⟩,⟨19,20,0,0,7⟩,⟨19,21,0,0,17⟩,⟨20,21,0,0,15⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem all_9_fast_2 : rows_9_chunk_2.all (fastRow3 decode 9) = true := by rfl
theorem all_9 : rows_9.all (checkRow3 decode 9) = true := by
  apply fastRows3_sound
  change (rows_9_chunk_0 ++ rows_9_chunk_1 ++ rows_9_chunk_2).all (fastRow3 decode 9) = true
  simp only [List.all_append, all_9_fast_0, all_9_fast_1, all_9_fast_2, Bool.true_and, Bool.and_true]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem keys_9 : rowKeys3 rows_9 = expected3 decode key W 9 := by decide
theorem rejected_9 : ∀ b c : Fin 43, Norm3 decode key 9 b c → (9,b,c) ∉ W → ¬ Covers (SignedK (decode ∘ tuple3 9 b c)) :=
  checkedShard3 decode key W 9 rows_9 all_9 keys_9
end Erdos934.AbelianSix.ProofData.D6_C43

/- UNCOMPILED. 55 exact stored missing-shift witnesses. -/
namespace Erdos934.AbelianSix.ProofData.D6_C43
def rows_10 : List (RejectRow3 43) := [⟨11,12,0,0,3⟩,⟨11,13,0,0,4⟩,⟨11,14,0,0,2⟩,⟨11,15,0,0,2⟩,⟨11,16,0,0,2⟩,⟨11,17,0,0,2⟩,⟨11,18,0,0,6⟩,⟨11,19,0,0,6⟩,⟨11,20,0,0,4⟩,⟨11,21,0,0,3⟩,⟨12,13,0,0,4⟩,⟨12,14,0,0,1⟩,⟨12,15,0,0,1⟩,⟨12,16,0,0,3⟩,⟨12,17,0,0,18⟩,⟨12,18,0,0,1⟩,⟨12,19,0,0,6⟩,⟨12,20,0,0,4⟩,⟨12,21,0,0,3⟩,⟨13,14,0,0,2⟩,⟨13,15,0,0,1⟩,⟨13,16,0,0,2⟩,⟨13,17,0,0,2⟩,⟨13,18,0,0,1⟩,⟨13,19,0,0,2⟩,⟨13,20,0,0,1⟩,⟨13,21,0,0,4⟩,⟨14,15,0,0,2⟩,⟨14,16,1,1,7⟩,⟨14,17,0,0,8⟩,⟨14,18,0,0,12⟩,⟨14,19,0,0,2⟩,⟨14,20,0,0,2⟩,⟨14,21,0,0,16⟩,⟨15,16,0,0,14⟩,⟨15,17,0,0,4⟩,⟨15,18,0,0,1⟩,⟨15,19,0,0,2⟩,⟨15,20,0,0,1⟩,⟨15,21,0,0,14⟩,⟨16,17,0,0,2⟩,⟨16,18,0,0,14⟩,⟨16,19,0,0,12⟩,⟨16,20,0,0,2⟩,⟨16,21,0,0,3⟩,⟨17,18,0,0,4⟩,⟨17,19,0,0,11⟩,⟨17,20,0,0,2⟩,⟨17,21,0,0,8⟩,⟨18,19,0,0,12⟩,⟨18,20,0,0,1⟩,⟨18,21,0,0,16⟩,⟨19,20,0,0,2⟩,⟨19,21,0,0,6⟩,⟨20,21,0,0,4⟩]
private def rows_10_chunk_0 : List (RejectRow3 43) := [⟨11,12,0,0,3⟩,⟨11,13,0,0,4⟩,⟨11,14,0,0,2⟩,⟨11,15,0,0,2⟩,⟨11,16,0,0,2⟩,⟨11,17,0,0,2⟩,⟨11,18,0,0,6⟩,⟨11,19,0,0,6⟩,⟨11,20,0,0,4⟩,⟨11,21,0,0,3⟩,⟨12,13,0,0,4⟩,⟨12,14,0,0,1⟩,⟨12,15,0,0,1⟩,⟨12,16,0,0,3⟩,⟨12,17,0,0,18⟩,⟨12,18,0,0,1⟩,⟨12,19,0,0,6⟩,⟨12,20,0,0,4⟩,⟨12,21,0,0,3⟩,⟨13,14,0,0,2⟩,⟨13,15,0,0,1⟩,⟨13,16,0,0,2⟩,⟨13,17,0,0,2⟩,⟨13,18,0,0,1⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem all_10_fast_0 : rows_10_chunk_0.all (fastRow3 decode 10) = true := by rfl
private def rows_10_chunk_1 : List (RejectRow3 43) := [⟨13,19,0,0,2⟩,⟨13,20,0,0,1⟩,⟨13,21,0,0,4⟩,⟨14,15,0,0,2⟩,⟨14,16,1,1,7⟩,⟨14,17,0,0,8⟩,⟨14,18,0,0,12⟩,⟨14,19,0,0,2⟩,⟨14,20,0,0,2⟩,⟨14,21,0,0,16⟩,⟨15,16,0,0,14⟩,⟨15,17,0,0,4⟩,⟨15,18,0,0,1⟩,⟨15,19,0,0,2⟩,⟨15,20,0,0,1⟩,⟨15,21,0,0,14⟩,⟨16,17,0,0,2⟩,⟨16,18,0,0,14⟩,⟨16,19,0,0,12⟩,⟨16,20,0,0,2⟩,⟨16,21,0,0,3⟩,⟨17,18,0,0,4⟩,⟨17,19,0,0,11⟩,⟨17,20,0,0,2⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem all_10_fast_1 : rows_10_chunk_1.all (fastRow3 decode 10) = true := by rfl
private def rows_10_chunk_2 : List (RejectRow3 43) := [⟨17,21,0,0,8⟩,⟨18,19,0,0,12⟩,⟨18,20,0,0,1⟩,⟨18,21,0,0,16⟩,⟨19,20,0,0,2⟩,⟨19,21,0,0,6⟩,⟨20,21,0,0,4⟩]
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
theorem rejected_10 : ∀ b c : Fin 43, Norm3 decode key 10 b c → (10,b,c) ∉ W → ¬ Covers (SignedK (decode ∘ tuple3 10 b c)) :=
  checkedShard3 decode key W 10 rows_10 all_10 keys_10
end Erdos934.AbelianSix.ProofData.D6_C43

/- UNCOMPILED. 45 exact stored missing-shift witnesses. -/
namespace Erdos934.AbelianSix.ProofData.D6_C43
def rows_11 : List (RejectRow3 43) := [⟨12,13,0,0,3⟩,⟨12,14,0,0,5⟩,⟨12,15,0,0,18⟩,⟨12,16,0,0,2⟩,⟨12,17,0,0,7⟩,⟨12,18,0,0,15⟩,⟨12,19,0,0,14⟩,⟨12,20,0,0,4⟩,⟨12,21,0,0,3⟩,⟨13,14,0,0,20⟩,⟨13,15,0,0,1⟩,⟨13,16,0,0,1⟩,⟨13,17,0,0,1⟩,⟨13,18,1,1,3⟩,⟨13,19,0,0,1⟩,⟨13,20,0,0,5⟩,⟨13,21,0,0,4⟩,⟨14,15,0,0,5⟩,⟨14,16,0,0,1⟩,⟨14,17,0,0,13⟩,⟨14,18,0,0,1⟩,⟨14,19,0,0,9⟩,⟨14,20,0,0,13⟩,⟨14,21,0,0,2⟩,⟨15,16,0,0,3⟩,⟨15,17,0,0,1⟩,⟨15,18,0,0,5⟩,⟨15,19,0,0,1⟩,⟨15,20,0,0,18⟩,⟨15,21,0,0,3⟩,⟨16,17,0,0,3⟩,⟨16,18,0,0,1⟩,⟨16,19,0,0,1⟩,⟨16,20,0,0,13⟩,⟨16,21,0,0,2⟩,⟨17,18,0,0,13⟩,⟨17,19,0,0,1⟩,⟨17,20,0,0,7⟩,⟨17,21,0,0,3⟩,⟨18,19,0,0,9⟩,⟨18,20,0,0,15⟩,⟨18,21,0,0,2⟩,⟨19,20,0,0,17⟩,⟨19,21,0,0,4⟩,⟨20,21,0,0,4⟩]
private def rows_11_chunk_0 : List (RejectRow3 43) := [⟨12,13,0,0,3⟩,⟨12,14,0,0,5⟩,⟨12,15,0,0,18⟩,⟨12,16,0,0,2⟩,⟨12,17,0,0,7⟩,⟨12,18,0,0,15⟩,⟨12,19,0,0,14⟩,⟨12,20,0,0,4⟩,⟨12,21,0,0,3⟩,⟨13,14,0,0,20⟩,⟨13,15,0,0,1⟩,⟨13,16,0,0,1⟩,⟨13,17,0,0,1⟩,⟨13,18,1,1,3⟩,⟨13,19,0,0,1⟩,⟨13,20,0,0,5⟩,⟨13,21,0,0,4⟩,⟨14,15,0,0,5⟩,⟨14,16,0,0,1⟩,⟨14,17,0,0,13⟩,⟨14,18,0,0,1⟩,⟨14,19,0,0,9⟩,⟨14,20,0,0,13⟩,⟨14,21,0,0,2⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem all_11_fast_0 : rows_11_chunk_0.all (fastRow3 decode 11) = true := by rfl
private def rows_11_chunk_1 : List (RejectRow3 43) := [⟨15,16,0,0,3⟩,⟨15,17,0,0,1⟩,⟨15,18,0,0,5⟩,⟨15,19,0,0,1⟩,⟨15,20,0,0,18⟩,⟨15,21,0,0,3⟩,⟨16,17,0,0,3⟩,⟨16,18,0,0,1⟩,⟨16,19,0,0,1⟩,⟨16,20,0,0,13⟩,⟨16,21,0,0,2⟩,⟨17,18,0,0,13⟩,⟨17,19,0,0,1⟩,⟨17,20,0,0,7⟩,⟨17,21,0,0,3⟩,⟨18,19,0,0,9⟩,⟨18,20,0,0,15⟩,⟨18,21,0,0,2⟩,⟨19,20,0,0,17⟩,⟨19,21,0,0,4⟩,⟨20,21,0,0,4⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem all_11_fast_1 : rows_11_chunk_1.all (fastRow3 decode 11) = true := by rfl
theorem all_11 : rows_11.all (checkRow3 decode 11) = true := by
  apply fastRows3_sound
  change (rows_11_chunk_0 ++ rows_11_chunk_1).all (fastRow3 decode 11) = true
  simp only [List.all_append, all_11_fast_0, all_11_fast_1, Bool.true_and, Bool.and_true]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem keys_11 : rowKeys3 rows_11 = expected3 decode key W 11 := by decide
theorem rejected_11 : ∀ b c : Fin 43, Norm3 decode key 11 b c → (11,b,c) ∉ W → ¬ Covers (SignedK (decode ∘ tuple3 11 b c)) :=
  checkedShard3 decode key W 11 rows_11 all_11 keys_11
end Erdos934.AbelianSix.ProofData.D6_C43

/- UNCOMPILED. 36 exact stored missing-shift witnesses. -/
namespace Erdos934.AbelianSix.ProofData.D6_C43
def rows_12 : List (RejectRow3 43) := [⟨13,14,0,0,8⟩,⟨13,15,0,0,8⟩,⟨13,16,0,0,10⟩,⟨13,17,0,0,10⟩,⟨13,18,0,0,2⟩,⟨13,19,0,0,2⟩,⟨13,20,0,0,16⟩,⟨13,21,0,0,15⟩,⟨14,15,0,0,6⟩,⟨14,16,0,0,6⟩,⟨14,17,0,0,1⟩,⟨14,18,0,0,9⟩,⟨14,19,0,0,1⟩,⟨14,20,0,0,13⟩,⟨14,21,0,0,6⟩,⟨15,16,0,0,2⟩,⟨15,17,0,0,6⟩,⟨15,18,0,0,8⟩,⟨15,19,0,0,2⟩,⟨15,20,0,0,2⟩,⟨15,21,0,0,8⟩,⟨16,17,0,0,6⟩,⟨16,18,0,0,17⟩,⟨16,19,0,0,2⟩,⟨16,20,0,0,2⟩,⟨16,21,0,0,14⟩,⟨17,18,0,0,10⟩,⟨17,19,0,0,1⟩,⟨17,20,0,0,10⟩,⟨17,21,0,0,6⟩,⟨18,19,0,0,2⟩,⟨18,20,0,0,16⟩,⟨18,21,0,0,14⟩,⟨19,20,0,0,2⟩,⟨19,21,0,0,4⟩,⟨20,21,0,0,5⟩]
private def rows_12_chunk_0 : List (RejectRow3 43) := [⟨13,14,0,0,8⟩,⟨13,15,0,0,8⟩,⟨13,16,0,0,10⟩,⟨13,17,0,0,10⟩,⟨13,18,0,0,2⟩,⟨13,19,0,0,2⟩,⟨13,20,0,0,16⟩,⟨13,21,0,0,15⟩,⟨14,15,0,0,6⟩,⟨14,16,0,0,6⟩,⟨14,17,0,0,1⟩,⟨14,18,0,0,9⟩,⟨14,19,0,0,1⟩,⟨14,20,0,0,13⟩,⟨14,21,0,0,6⟩,⟨15,16,0,0,2⟩,⟨15,17,0,0,6⟩,⟨15,18,0,0,8⟩,⟨15,19,0,0,2⟩,⟨15,20,0,0,2⟩,⟨15,21,0,0,8⟩,⟨16,17,0,0,6⟩,⟨16,18,0,0,17⟩,⟨16,19,0,0,2⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem all_12_fast_0 : rows_12_chunk_0.all (fastRow3 decode 12) = true := by rfl
private def rows_12_chunk_1 : List (RejectRow3 43) := [⟨16,20,0,0,2⟩,⟨16,21,0,0,14⟩,⟨17,18,0,0,10⟩,⟨17,19,0,0,1⟩,⟨17,20,0,0,10⟩,⟨17,21,0,0,6⟩,⟨18,19,0,0,2⟩,⟨18,20,0,0,16⟩,⟨18,21,0,0,14⟩,⟨19,20,0,0,2⟩,⟨19,21,0,0,4⟩,⟨20,21,0,0,5⟩]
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
theorem rejected_12 : ∀ b c : Fin 43, Norm3 decode key 12 b c → (12,b,c) ∉ W → ¬ Covers (SignedK (decode ∘ tuple3 12 b c)) :=
  checkedShard3 decode key W 12 rows_12 all_12 keys_12
end Erdos934.AbelianSix.ProofData.D6_C43

/- UNCOMPILED. 28 exact stored missing-shift witnesses. -/
namespace Erdos934.AbelianSix.ProofData.D6_C43
def rows_13 : List (RejectRow3 43) := [⟨14,15,0,0,5⟩,⟨14,16,0,0,5⟩,⟨14,17,0,0,5⟩,⟨14,18,0,0,10⟩,⟨14,19,0,0,9⟩,⟨14,20,0,0,5⟩,⟨14,21,0,0,10⟩,⟨15,16,0,0,5⟩,⟨15,17,0,0,1⟩,⟨15,18,0,0,9⟩,⟨15,19,0,0,1⟩,⟨15,20,0,0,1⟩,⟨15,21,0,0,3⟩,⟨16,17,0,0,5⟩,⟨16,18,0,1,19⟩,⟨16,19,0,0,9⟩,⟨16,20,0,0,5⟩,⟨16,21,0,0,15⟩,⟨17,18,0,0,2⟩,⟨17,19,0,0,1⟩,⟨17,20,0,0,1⟩,⟨17,21,0,0,2⟩,⟨18,19,0,0,3⟩,⟨18,20,0,0,9⟩,⟨18,21,0,0,2⟩,⟨19,20,0,0,15⟩,⟨19,21,0,0,20⟩,⟨20,21,0,0,18⟩]
private def rows_13_chunk_0 : List (RejectRow3 43) := [⟨14,15,0,0,5⟩,⟨14,16,0,0,5⟩,⟨14,17,0,0,5⟩,⟨14,18,0,0,10⟩,⟨14,19,0,0,9⟩,⟨14,20,0,0,5⟩,⟨14,21,0,0,10⟩,⟨15,16,0,0,5⟩,⟨15,17,0,0,1⟩,⟨15,18,0,0,9⟩,⟨15,19,0,0,1⟩,⟨15,20,0,0,1⟩,⟨15,21,0,0,3⟩,⟨16,17,0,0,5⟩,⟨16,18,0,1,19⟩,⟨16,19,0,0,9⟩,⟨16,20,0,0,5⟩,⟨16,21,0,0,15⟩,⟨17,18,0,0,2⟩,⟨17,19,0,0,1⟩,⟨17,20,0,0,1⟩,⟨17,21,0,0,2⟩,⟨18,19,0,0,3⟩,⟨18,20,0,0,9⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem all_13_fast_0 : rows_13_chunk_0.all (fastRow3 decode 13) = true := by rfl
private def rows_13_chunk_1 : List (RejectRow3 43) := [⟨18,21,0,0,2⟩,⟨19,20,0,0,15⟩,⟨19,21,0,0,20⟩,⟨20,21,0,0,18⟩]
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
theorem rejected_13 : ∀ b c : Fin 43, Norm3 decode key 13 b c → (13,b,c) ∉ W → ¬ Covers (SignedK (decode ∘ tuple3 13 b c)) :=
  checkedShard3 decode key W 13 rows_13 all_13 keys_13
end Erdos934.AbelianSix.ProofData.D6_C43

/- UNCOMPILED. 21 exact stored missing-shift witnesses. -/
namespace Erdos934.AbelianSix.ProofData.D6_C43
def rows_14 : List (RejectRow3 43) := [⟨15,16,0,0,4⟩,⟨15,17,0,0,4⟩,⟨15,18,0,0,2⟩,⟨15,19,0,0,2⟩,⟨15,20,0,0,2⟩,⟨15,21,0,0,2⟩,⟨16,17,0,0,6⟩,⟨16,18,0,0,6⟩,⟨16,19,0,0,7⟩,⟨16,20,0,0,19⟩,⟨16,21,0,0,4⟩,⟨17,18,0,0,16⟩,⟨17,19,0,0,6⟩,⟨17,20,0,0,4⟩,⟨17,21,0,0,16⟩,⟨18,19,0,0,2⟩,⟨18,20,0,0,13⟩,⟨18,21,0,0,2⟩,⟨19,20,0,0,2⟩,⟨19,21,0,0,18⟩,⟨20,21,0,0,4⟩]
private def rows_14_chunk_0 : List (RejectRow3 43) := [⟨15,16,0,0,4⟩,⟨15,17,0,0,4⟩,⟨15,18,0,0,2⟩,⟨15,19,0,0,2⟩,⟨15,20,0,0,2⟩,⟨15,21,0,0,2⟩,⟨16,17,0,0,6⟩,⟨16,18,0,0,6⟩,⟨16,19,0,0,7⟩,⟨16,20,0,0,19⟩,⟨16,21,0,0,4⟩,⟨17,18,0,0,16⟩,⟨17,19,0,0,6⟩,⟨17,20,0,0,4⟩,⟨17,21,0,0,16⟩,⟨18,19,0,0,2⟩,⟨18,20,0,0,13⟩,⟨18,21,0,0,2⟩,⟨19,20,0,0,2⟩,⟨19,21,0,0,18⟩,⟨20,21,0,0,4⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem all_14_fast_0 : rows_14_chunk_0.all (fastRow3 decode 14) = true := by rfl
theorem all_14 : rows_14.all (checkRow3 decode 14) = true := by
  apply fastRows3_sound
  change (rows_14_chunk_0).all (fastRow3 decode 14) = true
  simp only [List.all_append, all_14_fast_0, Bool.true_and, Bool.and_true]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem keys_14 : rowKeys3 rows_14 = expected3 decode key W 14 := by decide
theorem rejected_14 : ∀ b c : Fin 43, Norm3 decode key 14 b c → (14,b,c) ∉ W → ¬ Covers (SignedK (decode ∘ tuple3 14 b c)) :=
  checkedShard3 decode key W 14 rows_14 all_14 keys_14
end Erdos934.AbelianSix.ProofData.D6_C43

/- UNCOMPILED. 15 exact stored missing-shift witnesses. -/
namespace Erdos934.AbelianSix.ProofData.D6_C43
def rows_15 : List (RejectRow3 43) := [⟨16,17,0,0,7⟩,⟨16,18,0,0,20⟩,⟨16,19,0,0,21⟩,⟨16,20,0,0,6⟩,⟨16,21,0,0,18⟩,⟨17,18,0,1,20⟩,⟨17,19,0,0,1⟩,⟨17,20,0,0,1⟩,⟨17,21,0,0,3⟩,⟨18,19,0,0,17⟩,⟨18,20,0,0,1⟩,⟨18,21,0,0,17⟩,⟨19,20,0,0,17⟩,⟨19,21,1,1,8⟩,⟨20,21,0,0,4⟩]
private def rows_15_chunk_0 : List (RejectRow3 43) := [⟨16,17,0,0,7⟩,⟨16,18,0,0,20⟩,⟨16,19,0,0,21⟩,⟨16,20,0,0,6⟩,⟨16,21,0,0,18⟩,⟨17,18,0,1,20⟩,⟨17,19,0,0,1⟩,⟨17,20,0,0,1⟩,⟨17,21,0,0,3⟩,⟨18,19,0,0,17⟩,⟨18,20,0,0,1⟩,⟨18,21,0,0,17⟩,⟨19,20,0,0,17⟩,⟨19,21,1,1,8⟩,⟨20,21,0,0,4⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem all_15_fast_0 : rows_15_chunk_0.all (fastRow3 decode 15) = true := by rfl
theorem all_15 : rows_15.all (checkRow3 decode 15) = true := by
  apply fastRows3_sound
  change (rows_15_chunk_0).all (fastRow3 decode 15) = true
  simp only [List.all_append, all_15_fast_0, Bool.true_and, Bool.and_true]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem keys_15 : rowKeys3 rows_15 = expected3 decode key W 15 := by decide
theorem rejected_15 : ∀ b c : Fin 43, Norm3 decode key 15 b c → (15,b,c) ∉ W → ¬ Covers (SignedK (decode ∘ tuple3 15 b c)) :=
  checkedShard3 decode key W 15 rows_15 all_15 keys_15
end Erdos934.AbelianSix.ProofData.D6_C43

/- UNCOMPILED. 10 exact stored missing-shift witnesses. -/
namespace Erdos934.AbelianSix.ProofData.D6_C43
def rows_16 : List (RejectRow3 43) := [⟨17,18,0,0,3⟩,⟨17,19,0,0,4⟩,⟨17,20,0,0,2⟩,⟨17,21,0,0,2⟩,⟨18,19,0,0,4⟩,⟨18,20,0,0,1⟩,⟨18,21,0,0,8⟩,⟨19,20,0,0,2⟩,⟨19,21,0,0,4⟩,⟨20,21,0,0,8⟩]
private def rows_16_chunk_0 : List (RejectRow3 43) := [⟨17,18,0,0,3⟩,⟨17,19,0,0,4⟩,⟨17,20,0,0,2⟩,⟨17,21,0,0,2⟩,⟨18,19,0,0,4⟩,⟨18,20,0,0,1⟩,⟨18,21,0,0,8⟩,⟨19,20,0,0,2⟩,⟨19,21,0,0,4⟩,⟨20,21,0,0,8⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem all_16_fast_0 : rows_16_chunk_0.all (fastRow3 decode 16) = true := by rfl
theorem all_16 : rows_16.all (checkRow3 decode 16) = true := by
  apply fastRows3_sound
  change (rows_16_chunk_0).all (fastRow3 decode 16) = true
  simp only [List.all_append, all_16_fast_0, Bool.true_and, Bool.and_true]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem keys_16 : rowKeys3 rows_16 = expected3 decode key W 16 := by decide
theorem rejected_16 : ∀ b c : Fin 43, Norm3 decode key 16 b c → (16,b,c) ∉ W → ¬ Covers (SignedK (decode ∘ tuple3 16 b c)) :=
  checkedShard3 decode key W 16 rows_16 all_16 keys_16
end Erdos934.AbelianSix.ProofData.D6_C43

/- UNCOMPILED. 6 exact stored missing-shift witnesses. -/
namespace Erdos934.AbelianSix.ProofData.D6_C43
def rows_17 : List (RejectRow3 43) := [⟨18,19,0,0,3⟩,⟨18,20,0,0,4⟩,⟨18,21,0,0,2⟩,⟨19,20,1,1,8⟩,⟨19,21,0,0,6⟩,⟨20,21,0,0,7⟩]
private def rows_17_chunk_0 : List (RejectRow3 43) := [⟨18,19,0,0,3⟩,⟨18,20,0,0,4⟩,⟨18,21,0,0,2⟩,⟨19,20,1,1,8⟩,⟨19,21,0,0,6⟩,⟨20,21,0,0,7⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem all_17_fast_0 : rows_17_chunk_0.all (fastRow3 decode 17) = true := by rfl
theorem all_17 : rows_17.all (checkRow3 decode 17) = true := by
  apply fastRows3_sound
  change (rows_17_chunk_0).all (fastRow3 decode 17) = true
  simp only [List.all_append, all_17_fast_0, Bool.true_and, Bool.and_true]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem keys_17 : rowKeys3 rows_17 = expected3 decode key W 17 := by decide
theorem rejected_17 : ∀ b c : Fin 43, Norm3 decode key 17 b c → (17,b,c) ∉ W → ¬ Covers (SignedK (decode ∘ tuple3 17 b c)) :=
  checkedShard3 decode key W 17 rows_17 all_17 keys_17
end Erdos934.AbelianSix.ProofData.D6_C43

/- UNCOMPILED. 3 exact stored missing-shift witnesses. -/
namespace Erdos934.AbelianSix.ProofData.D6_C43
def rows_18 : List (RejectRow3 43) := [⟨19,20,0,0,8⟩,⟨19,21,0,0,8⟩,⟨20,21,0,0,6⟩]
private def rows_18_chunk_0 : List (RejectRow3 43) := [⟨19,20,0,0,8⟩,⟨19,21,0,0,8⟩,⟨20,21,0,0,6⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem all_18_fast_0 : rows_18_chunk_0.all (fastRow3 decode 18) = true := by rfl
theorem all_18 : rows_18.all (checkRow3 decode 18) = true := by
  apply fastRows3_sound
  change (rows_18_chunk_0).all (fastRow3 decode 18) = true
  simp only [List.all_append, all_18_fast_0, Bool.true_and, Bool.and_true]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem keys_18 : rowKeys3 rows_18 = expected3 decode key W 18 := by decide
theorem rejected_18 : ∀ b c : Fin 43, Norm3 decode key 18 b c → (18,b,c) ∉ W → ¬ Covers (SignedK (decode ∘ tuple3 18 b c)) :=
  checkedShard3 decode key W 18 rows_18 all_18 keys_18
end Erdos934.AbelianSix.ProofData.D6_C43

/- UNCOMPILED. 1 exact stored missing-shift witnesses. -/
namespace Erdos934.AbelianSix.ProofData.D6_C43
def rows_19 : List (RejectRow3 43) := [⟨20,21,0,0,6⟩]
private def rows_19_chunk_0 : List (RejectRow3 43) := [⟨20,21,0,0,6⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem all_19_fast_0 : rows_19_chunk_0.all (fastRow3 decode 19) = true := by rfl
theorem all_19 : rows_19.all (checkRow3 decode 19) = true := by
  apply fastRows3_sound
  change (rows_19_chunk_0).all (fastRow3 decode 19) = true
  simp only [List.all_append, all_19_fast_0, Bool.true_and, Bool.and_true]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem keys_19 : rowKeys3 rows_19 = expected3 decode key W 19 := by decide
theorem rejected_19 : ∀ b c : Fin 43, Norm3 decode key 19 b c → (19,b,c) ∉ W → ¬ Covers (SignedK (decode ∘ tuple3 19 b c)) :=
  checkedShard3 decode key W 19 rows_19 all_19 keys_19
end Erdos934.AbelianSix.ProofData.D6_C43

