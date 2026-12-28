import FastReject
import Erdos934Cert.D6_C40_Base
/- UNCOMPILED. 66 exact stored missing-shift witnesses. -/
namespace Erdos934.AbelianSix.ProofData.D6_C40
def rows_7 : List (RejectRow3 40) := [⟨8,9,0,0,3⟩,⟨8,10,0,0,12⟩,⟨8,11,0,0,2⟩,⟨8,12,0,0,10⟩,⟨8,13,0,0,3⟩,⟨8,14,0,0,2⟩,⟨8,15,0,0,2⟩,⟨8,16,0,0,3⟩,⟨8,17,0,0,4⟩,⟨8,18,0,0,2⟩,⟨8,19,0,0,3⟩,⟨9,10,1,1,4⟩,⟨9,11,0,0,1⟩,⟨9,12,0,0,1⟩,⟨9,13,0,0,8⟩,⟨9,14,0,0,1⟩,⟨9,15,0,0,4⟩,⟨9,16,0,0,3⟩,⟨9,17,0,0,4⟩,⟨9,18,0,0,1⟩,⟨9,19,0,0,1⟩,⟨10,11,0,0,2⟩,⟨10,12,0,0,1⟩,⟨10,13,0,0,2⟩,⟨10,14,0,0,1⟩,⟨10,15,0,0,6⟩,⟨10,16,0,0,5⟩,⟨10,17,0,0,2⟩,⟨10,18,0,0,2⟩,⟨10,19,0,0,1⟩,⟨11,12,0,0,13⟩,⟨11,13,0,0,8⟩,⟨11,14,0,0,1⟩,⟨11,15,0,0,2⟩,⟨11,16,1,1,1⟩,⟨11,17,0,0,2⟩,⟨11,18,0,0,1⟩,⟨11,19,0,0,6⟩,⟨12,13,0,0,3⟩,⟨12,14,0,0,1⟩,⟨12,15,0,2,36⟩,⟨12,16,0,0,6⟩,⟨12,17,0,0,8⟩,⟨12,18,0,0,20⟩,⟨12,19,0,0,1⟩,⟨13,14,0,0,2⟩,⟨13,15,0,0,4⟩,⟨13,16,0,0,5⟩,⟨13,17,0,0,2⟩,⟨13,18,0,0,10⟩,⟨13,19,0,0,3⟩,⟨14,15,0,0,2⟩,⟨14,16,0,0,4⟩,⟨14,17,0,0,8⟩,⟨14,18,0,0,2⟩,⟨14,19,0,0,1⟩,⟨15,16,0,0,4⟩,⟨15,17,0,0,4⟩,⟨15,18,0,0,2⟩,⟨15,19,0,0,16⟩,⟨16,17,0,0,4⟩,⟨16,18,0,0,12⟩,⟨16,19,0,0,6⟩,⟨17,18,0,0,20⟩,⟨17,19,0,0,8⟩,⟨18,19,0,0,13⟩]
private def rows_7_chunk_0 : List (RejectRow3 40) := [⟨8,9,0,0,3⟩,⟨8,10,0,0,12⟩,⟨8,11,0,0,2⟩,⟨8,12,0,0,10⟩,⟨8,13,0,0,3⟩,⟨8,14,0,0,2⟩,⟨8,15,0,0,2⟩,⟨8,16,0,0,3⟩,⟨8,17,0,0,4⟩,⟨8,18,0,0,2⟩,⟨8,19,0,0,3⟩,⟨9,10,1,1,4⟩,⟨9,11,0,0,1⟩,⟨9,12,0,0,1⟩,⟨9,13,0,0,8⟩,⟨9,14,0,0,1⟩,⟨9,15,0,0,4⟩,⟨9,16,0,0,3⟩,⟨9,17,0,0,4⟩,⟨9,18,0,0,1⟩,⟨9,19,0,0,1⟩,⟨10,11,0,0,2⟩,⟨10,12,0,0,1⟩,⟨10,13,0,0,2⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem all_7_fast_0 : rows_7_chunk_0.all (fastRow3 decode 7) = true := by rfl
private def rows_7_chunk_1 : List (RejectRow3 40) := [⟨10,14,0,0,1⟩,⟨10,15,0,0,6⟩,⟨10,16,0,0,5⟩,⟨10,17,0,0,2⟩,⟨10,18,0,0,2⟩,⟨10,19,0,0,1⟩,⟨11,12,0,0,13⟩,⟨11,13,0,0,8⟩,⟨11,14,0,0,1⟩,⟨11,15,0,0,2⟩,⟨11,16,1,1,1⟩,⟨11,17,0,0,2⟩,⟨11,18,0,0,1⟩,⟨11,19,0,0,6⟩,⟨12,13,0,0,3⟩,⟨12,14,0,0,1⟩,⟨12,15,0,2,36⟩,⟨12,16,0,0,6⟩,⟨12,17,0,0,8⟩,⟨12,18,0,0,20⟩,⟨12,19,0,0,1⟩,⟨13,14,0,0,2⟩,⟨13,15,0,0,4⟩,⟨13,16,0,0,5⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem all_7_fast_1 : rows_7_chunk_1.all (fastRow3 decode 7) = true := by rfl
private def rows_7_chunk_2 : List (RejectRow3 40) := [⟨13,17,0,0,2⟩,⟨13,18,0,0,10⟩,⟨13,19,0,0,3⟩,⟨14,15,0,0,2⟩,⟨14,16,0,0,4⟩,⟨14,17,0,0,8⟩,⟨14,18,0,0,2⟩,⟨14,19,0,0,1⟩,⟨15,16,0,0,4⟩,⟨15,17,0,0,4⟩,⟨15,18,0,0,2⟩,⟨15,19,0,0,16⟩,⟨16,17,0,0,4⟩,⟨16,18,0,0,12⟩,⟨16,19,0,0,6⟩,⟨17,18,0,0,20⟩,⟨17,19,0,0,8⟩,⟨18,19,0,0,13⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem all_7_fast_2 : rows_7_chunk_2.all (fastRow3 decode 7) = true := by rfl
theorem all_7 : rows_7.all (checkRow3 decode 7) = true := by
  apply fastRows3_sound
  change (rows_7_chunk_0 ++ rows_7_chunk_1 ++ rows_7_chunk_2).all (fastRow3 decode 7) = true
  simp only [List.all_append, all_7_fast_0, all_7_fast_1, all_7_fast_2, Bool.true_and, Bool.and_true]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem keys_7 : rowKeys3 rows_7 = expected3 decode key W 7 := by decide
theorem rejected_7 : ∀ b c : Fin 40, Norm3 decode key 7 b c → (7,b,c) ∉ W → ¬ Covers (SignedK (decode ∘ tuple3 7 b c)) :=
  checkedShard3 decode key W 7 rows_7 all_7 keys_7
end Erdos934.AbelianSix.ProofData.D6_C40

/- UNCOMPILED. 55 exact stored missing-shift witnesses. -/
namespace Erdos934.AbelianSix.ProofData.D6_C40
def rows_8 : List (RejectRow3 40) := [⟨9,10,0,0,3⟩,⟨9,11,0,0,4⟩,⟨9,12,0,0,2⟩,⟨9,13,0,0,2⟩,⟨9,14,0,0,11⟩,⟨9,15,0,0,3⟩,⟨9,16,0,0,2⟩,⟨9,17,0,0,3⟩,⟨9,18,0,0,3⟩,⟨9,19,0,1,5⟩,⟨10,11,0,0,4⟩,⟨10,12,0,0,1⟩,⟨10,13,0,0,1⟩,⟨10,14,0,0,1⟩,⟨10,15,0,0,4⟩,⟨10,16,0,0,1⟩,⟨10,17,0,0,3⟩,⟨10,18,0,0,1⟩,⟨10,19,0,0,4⟩,⟨11,12,0,0,2⟩,⟨11,13,0,0,1⟩,⟨11,14,0,0,1⟩,⟨11,15,0,0,20⟩,⟨11,16,0,0,1⟩,⟨11,17,2,2,10⟩,⟨11,18,0,0,9⟩,⟨11,19,0,0,1⟩,⟨12,13,0,0,2⟩,⟨12,14,0,0,1⟩,⟨12,15,0,0,6⟩,⟨12,16,0,0,1⟩,⟨12,17,0,0,10⟩,⟨12,18,0,0,1⟩,⟨12,19,0,0,14⟩,⟨13,14,0,0,15⟩,⟨13,15,1,1,9⟩,⟨13,16,0,0,1⟩,⟨13,17,0,0,20⟩,⟨13,18,0,0,7⟩,⟨13,19,0,0,1⟩,⟨14,15,0,0,5⟩,⟨14,16,0,0,1⟩,⟨14,17,0,0,13⟩,⟨14,18,0,0,1⟩,⟨14,19,0,0,9⟩,⟨15,16,0,0,3⟩,⟨15,17,0,0,3⟩,⟨15,18,0,0,13⟩,⟨15,19,0,0,20⟩,⟨16,17,0,0,3⟩,⟨16,18,0,0,1⟩,⟨16,19,0,0,1⟩,⟨17,18,0,0,11⟩,⟨17,19,0,0,18⟩,⟨18,19,0,0,15⟩]
private def rows_8_chunk_0 : List (RejectRow3 40) := [⟨9,10,0,0,3⟩,⟨9,11,0,0,4⟩,⟨9,12,0,0,2⟩,⟨9,13,0,0,2⟩,⟨9,14,0,0,11⟩,⟨9,15,0,0,3⟩,⟨9,16,0,0,2⟩,⟨9,17,0,0,3⟩,⟨9,18,0,0,3⟩,⟨9,19,0,1,5⟩,⟨10,11,0,0,4⟩,⟨10,12,0,0,1⟩,⟨10,13,0,0,1⟩,⟨10,14,0,0,1⟩,⟨10,15,0,0,4⟩,⟨10,16,0,0,1⟩,⟨10,17,0,0,3⟩,⟨10,18,0,0,1⟩,⟨10,19,0,0,4⟩,⟨11,12,0,0,2⟩,⟨11,13,0,0,1⟩,⟨11,14,0,0,1⟩,⟨11,15,0,0,20⟩,⟨11,16,0,0,1⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem all_8_fast_0 : rows_8_chunk_0.all (fastRow3 decode 8) = true := by rfl
private def rows_8_chunk_1 : List (RejectRow3 40) := [⟨11,17,2,2,10⟩,⟨11,18,0,0,9⟩,⟨11,19,0,0,1⟩,⟨12,13,0,0,2⟩,⟨12,14,0,0,1⟩,⟨12,15,0,0,6⟩,⟨12,16,0,0,1⟩,⟨12,17,0,0,10⟩,⟨12,18,0,0,1⟩,⟨12,19,0,0,14⟩,⟨13,14,0,0,15⟩,⟨13,15,1,1,9⟩,⟨13,16,0,0,1⟩,⟨13,17,0,0,20⟩,⟨13,18,0,0,7⟩,⟨13,19,0,0,1⟩,⟨14,15,0,0,5⟩,⟨14,16,0,0,1⟩,⟨14,17,0,0,13⟩,⟨14,18,0,0,1⟩,⟨14,19,0,0,9⟩,⟨15,16,0,0,3⟩,⟨15,17,0,0,3⟩,⟨15,18,0,0,13⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem all_8_fast_1 : rows_8_chunk_1.all (fastRow3 decode 8) = true := by rfl
private def rows_8_chunk_2 : List (RejectRow3 40) := [⟨15,19,0,0,20⟩,⟨16,17,0,0,3⟩,⟨16,18,0,0,1⟩,⟨16,19,0,0,1⟩,⟨17,18,0,0,11⟩,⟨17,19,0,0,18⟩,⟨18,19,0,0,15⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem all_8_fast_2 : rows_8_chunk_2.all (fastRow3 decode 8) = true := by rfl
theorem all_8 : rows_8.all (checkRow3 decode 8) = true := by
  apply fastRows3_sound
  change (rows_8_chunk_0 ++ rows_8_chunk_1 ++ rows_8_chunk_2).all (fastRow3 decode 8) = true
  simp only [List.all_append, all_8_fast_0, all_8_fast_1, all_8_fast_2, Bool.true_and, Bool.and_true]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem keys_8 : rowKeys3 rows_8 = expected3 decode key W 8 := by decide
theorem rejected_8 : ∀ b c : Fin 40, Norm3 decode key 8 b c → (8,b,c) ∉ W → ¬ Covers (SignedK (decode ∘ tuple3 8 b c)) :=
  checkedShard3 decode key W 8 rows_8 all_8 keys_8
end Erdos934.AbelianSix.ProofData.D6_C40

/- UNCOMPILED. 45 exact stored missing-shift witnesses. -/
namespace Erdos934.AbelianSix.ProofData.D6_C40
def rows_9 : List (RejectRow3 40) := [⟨10,11,0,0,3⟩,⟨10,12,0,0,4⟩,⟨10,13,0,0,2⟩,⟨10,14,0,0,2⟩,⟨10,15,0,0,2⟩,⟨10,16,0,0,4⟩,⟨10,17,1,1,5⟩,⟨10,18,0,0,2⟩,⟨10,19,0,0,4⟩,⟨11,12,0,0,4⟩,⟨11,13,0,0,1⟩,⟨11,14,0,0,1⟩,⟨11,15,0,0,8⟩,⟨11,16,0,0,3⟩,⟨11,17,0,0,4⟩,⟨11,18,0,0,1⟩,⟨11,19,0,0,4⟩,⟨12,13,0,0,2⟩,⟨12,14,0,0,1⟩,⟨12,15,0,0,2⟩,⟨12,16,0,0,11⟩,⟨12,17,0,2,36⟩,⟨12,18,0,0,2⟩,⟨12,19,0,0,4⟩,⟨13,14,0,0,2⟩,⟨13,15,0,0,8⟩,⟨13,16,0,0,10⟩,⟨13,17,0,0,2⟩,⟨13,18,0,0,1⟩,⟨13,19,0,0,16⟩,⟨14,15,1,1,7⟩,⟨14,16,0,0,20⟩,⟨14,17,0,0,2⟩,⟨14,18,0,0,2⟩,⟨14,19,0,0,6⟩,⟨15,16,0,0,4⟩,⟨15,17,0,0,4⟩,⟨15,18,0,0,8⟩,⟨15,19,0,0,8⟩,⟨16,17,0,0,4⟩,⟨16,18,0,0,10⟩,⟨16,19,0,0,20⟩,⟨17,18,0,0,2⟩,⟨17,19,0,0,16⟩,⟨18,19,0,0,14⟩]
private def rows_9_chunk_0 : List (RejectRow3 40) := [⟨10,11,0,0,3⟩,⟨10,12,0,0,4⟩,⟨10,13,0,0,2⟩,⟨10,14,0,0,2⟩,⟨10,15,0,0,2⟩,⟨10,16,0,0,4⟩,⟨10,17,1,1,5⟩,⟨10,18,0,0,2⟩,⟨10,19,0,0,4⟩,⟨11,12,0,0,4⟩,⟨11,13,0,0,1⟩,⟨11,14,0,0,1⟩,⟨11,15,0,0,8⟩,⟨11,16,0,0,3⟩,⟨11,17,0,0,4⟩,⟨11,18,0,0,1⟩,⟨11,19,0,0,4⟩,⟨12,13,0,0,2⟩,⟨12,14,0,0,1⟩,⟨12,15,0,0,2⟩,⟨12,16,0,0,11⟩,⟨12,17,0,2,36⟩,⟨12,18,0,0,2⟩,⟨12,19,0,0,4⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem all_9_fast_0 : rows_9_chunk_0.all (fastRow3 decode 9) = true := by rfl
private def rows_9_chunk_1 : List (RejectRow3 40) := [⟨13,14,0,0,2⟩,⟨13,15,0,0,8⟩,⟨13,16,0,0,10⟩,⟨13,17,0,0,2⟩,⟨13,18,0,0,1⟩,⟨13,19,0,0,16⟩,⟨14,15,1,1,7⟩,⟨14,16,0,0,20⟩,⟨14,17,0,0,2⟩,⟨14,18,0,0,2⟩,⟨14,19,0,0,6⟩,⟨15,16,0,0,4⟩,⟨15,17,0,0,4⟩,⟨15,18,0,0,8⟩,⟨15,19,0,0,8⟩,⟨16,17,0,0,4⟩,⟨16,18,0,0,10⟩,⟨16,19,0,0,20⟩,⟨17,18,0,0,2⟩,⟨17,19,0,0,16⟩,⟨18,19,0,0,14⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem all_9_fast_1 : rows_9_chunk_1.all (fastRow3 decode 9) = true := by rfl
theorem all_9 : rows_9.all (checkRow3 decode 9) = true := by
  apply fastRows3_sound
  change (rows_9_chunk_0 ++ rows_9_chunk_1).all (fastRow3 decode 9) = true
  simp only [List.all_append, all_9_fast_0, all_9_fast_1, Bool.true_and, Bool.and_true]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem keys_9 : rowKeys3 rows_9 = expected3 decode key W 9 := by decide
theorem rejected_9 : ∀ b c : Fin 40, Norm3 decode key 9 b c → (9,b,c) ∉ W → ¬ Covers (SignedK (decode ∘ tuple3 9 b c)) :=
  checkedShard3 decode key W 9 rows_9 all_9 keys_9
end Erdos934.AbelianSix.ProofData.D6_C40

/- UNCOMPILED. 36 exact stored missing-shift witnesses. -/
namespace Erdos934.AbelianSix.ProofData.D6_C40
def rows_10 : List (RejectRow3 40) := [⟨11,12,0,0,3⟩,⟨11,13,0,0,5⟩,⟨11,14,0,0,17⟩,⟨11,15,0,0,2⟩,⟨11,16,0,0,7⟩,⟨11,17,0,0,5⟩,⟨11,18,0,0,5⟩,⟨11,19,0,0,3⟩,⟨12,13,0,0,19⟩,⟨12,14,0,0,1⟩,⟨12,15,0,0,1⟩,⟨12,16,0,0,1⟩,⟨12,17,0,0,9⟩,⟨12,18,0,0,1⟩,⟨12,19,0,0,4⟩,⟨13,14,0,0,5⟩,⟨13,15,0,0,1⟩,⟨13,16,0,0,5⟩,⟨13,17,0,0,1⟩,⟨13,18,0,0,11⟩,⟨13,19,0,0,5⟩,⟨14,15,0,0,3⟩,⟨14,16,0,0,1⟩,⟨14,17,0,0,5⟩,⟨14,18,0,0,1⟩,⟨14,19,0,0,13⟩,⟨15,16,0,0,3⟩,⟨15,17,0,0,1⟩,⟨15,18,0,0,1⟩,⟨15,19,0,0,3⟩,⟨16,17,0,0,5⟩,⟨16,18,0,0,1⟩,⟨16,19,0,0,17⟩,⟨17,18,0,0,19⟩,⟨17,19,0,0,5⟩,⟨18,19,0,0,5⟩]
private def rows_10_chunk_0 : List (RejectRow3 40) := [⟨11,12,0,0,3⟩,⟨11,13,0,0,5⟩,⟨11,14,0,0,17⟩,⟨11,15,0,0,2⟩,⟨11,16,0,0,7⟩,⟨11,17,0,0,5⟩,⟨11,18,0,0,5⟩,⟨11,19,0,0,3⟩,⟨12,13,0,0,19⟩,⟨12,14,0,0,1⟩,⟨12,15,0,0,1⟩,⟨12,16,0,0,1⟩,⟨12,17,0,0,9⟩,⟨12,18,0,0,1⟩,⟨12,19,0,0,4⟩,⟨13,14,0,0,5⟩,⟨13,15,0,0,1⟩,⟨13,16,0,0,5⟩,⟨13,17,0,0,1⟩,⟨13,18,0,0,11⟩,⟨13,19,0,0,5⟩,⟨14,15,0,0,3⟩,⟨14,16,0,0,1⟩,⟨14,17,0,0,5⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem all_10_fast_0 : rows_10_chunk_0.all (fastRow3 decode 10) = true := by rfl
private def rows_10_chunk_1 : List (RejectRow3 40) := [⟨14,18,0,0,1⟩,⟨14,19,0,0,13⟩,⟨15,16,0,0,3⟩,⟨15,17,0,0,1⟩,⟨15,18,0,0,1⟩,⟨15,19,0,0,3⟩,⟨16,17,0,0,5⟩,⟨16,18,0,0,1⟩,⟨16,19,0,0,17⟩,⟨17,18,0,0,19⟩,⟨17,19,0,0,5⟩,⟨18,19,0,0,5⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem all_10_fast_1 : rows_10_chunk_1.all (fastRow3 decode 10) = true := by rfl
theorem all_10 : rows_10.all (checkRow3 decode 10) = true := by
  apply fastRows3_sound
  change (rows_10_chunk_0 ++ rows_10_chunk_1).all (fastRow3 decode 10) = true
  simp only [List.all_append, all_10_fast_0, all_10_fast_1, Bool.true_and, Bool.and_true]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem keys_10 : rowKeys3 rows_10 = expected3 decode key W 10 := by decide
theorem rejected_10 : ∀ b c : Fin 40, Norm3 decode key 10 b c → (10,b,c) ∉ W → ¬ Covers (SignedK (decode ∘ tuple3 10 b c)) :=
  checkedShard3 decode key W 10 rows_10 all_10 keys_10
end Erdos934.AbelianSix.ProofData.D6_C40

/- UNCOMPILED. 28 exact stored missing-shift witnesses. -/
namespace Erdos934.AbelianSix.ProofData.D6_C40
def rows_11 : List (RejectRow3 40) := [⟨12,13,0,0,8⟩,⟨12,14,0,0,19⟩,⟨12,15,0,0,9⟩,⟨12,16,0,0,9⟩,⟨12,17,0,0,2⟩,⟨12,18,0,0,2⟩,⟨12,19,0,0,14⟩,⟨13,14,0,0,6⟩,⟨13,15,0,0,6⟩,⟨13,16,0,0,1⟩,⟨13,17,0,0,8⟩,⟨13,18,0,0,1⟩,⟨13,19,0,0,4⟩,⟨14,15,0,0,2⟩,⟨14,16,0,0,20⟩,⟨14,17,0,0,10⟩,⟨14,18,0,0,2⟩,⟨14,19,0,0,20⟩,⟨15,16,0,0,17⟩,⟨15,17,0,0,16⟩,⟨15,18,0,0,2⟩,⟨15,19,0,0,12⟩,⟨16,17,0,0,9⟩,⟨16,18,0,0,1⟩,⟨16,19,0,0,4⟩,⟨17,18,0,0,2⟩,⟨17,19,0,0,14⟩,⟨18,19,0,0,5⟩]
private def rows_11_chunk_0 : List (RejectRow3 40) := [⟨12,13,0,0,8⟩,⟨12,14,0,0,19⟩,⟨12,15,0,0,9⟩,⟨12,16,0,0,9⟩,⟨12,17,0,0,2⟩,⟨12,18,0,0,2⟩,⟨12,19,0,0,14⟩,⟨13,14,0,0,6⟩,⟨13,15,0,0,6⟩,⟨13,16,0,0,1⟩,⟨13,17,0,0,8⟩,⟨13,18,0,0,1⟩,⟨13,19,0,0,4⟩,⟨14,15,0,0,2⟩,⟨14,16,0,0,20⟩,⟨14,17,0,0,10⟩,⟨14,18,0,0,2⟩,⟨14,19,0,0,20⟩,⟨15,16,0,0,17⟩,⟨15,17,0,0,16⟩,⟨15,18,0,0,2⟩,⟨15,19,0,0,12⟩,⟨16,17,0,0,9⟩,⟨16,18,0,0,1⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem all_11_fast_0 : rows_11_chunk_0.all (fastRow3 decode 11) = true := by rfl
private def rows_11_chunk_1 : List (RejectRow3 40) := [⟨16,19,0,0,4⟩,⟨17,18,0,0,2⟩,⟨17,19,0,0,14⟩,⟨18,19,0,0,5⟩]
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
theorem rejected_11 : ∀ b c : Fin 40, Norm3 decode key 11 b c → (11,b,c) ∉ W → ¬ Covers (SignedK (decode ∘ tuple3 11 b c)) :=
  checkedShard3 decode key W 11 rows_11 all_11 keys_11
end Erdos934.AbelianSix.ProofData.D6_C40

/- UNCOMPILED. 21 exact stored missing-shift witnesses. -/
namespace Erdos934.AbelianSix.ProofData.D6_C40
def rows_12 : List (RejectRow3 40) := [⟨13,14,0,0,5⟩,⟨13,15,0,0,5⟩,⟨13,16,0,0,5⟩,⟨13,17,0,0,9⟩,⟨13,18,0,0,20⟩,⟨13,19,0,0,17⟩,⟨14,15,0,0,5⟩,⟨14,16,0,0,1⟩,⟨14,17,0,0,8⟩,⟨14,18,0,0,1⟩,⟨14,19,0,0,1⟩,⟨15,16,0,0,5⟩,⟨15,17,0,0,19⟩,⟨15,18,0,0,11⟩,⟨15,19,0,0,11⟩,⟨16,17,0,0,2⟩,⟨16,18,0,0,1⟩,⟨16,19,0,0,1⟩,⟨17,18,0,0,3⟩,⟨17,19,0,0,13⟩,⟨18,19,0,0,17⟩]
private def rows_12_chunk_0 : List (RejectRow3 40) := [⟨13,14,0,0,5⟩,⟨13,15,0,0,5⟩,⟨13,16,0,0,5⟩,⟨13,17,0,0,9⟩,⟨13,18,0,0,20⟩,⟨13,19,0,0,17⟩,⟨14,15,0,0,5⟩,⟨14,16,0,0,1⟩,⟨14,17,0,0,8⟩,⟨14,18,0,0,1⟩,⟨14,19,0,0,1⟩,⟨15,16,0,0,5⟩,⟨15,17,0,0,19⟩,⟨15,18,0,0,11⟩,⟨15,19,0,0,11⟩,⟨16,17,0,0,2⟩,⟨16,18,0,0,1⟩,⟨16,19,0,0,1⟩,⟨17,18,0,0,3⟩,⟨17,19,0,0,13⟩,⟨18,19,0,0,17⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem all_12_fast_0 : rows_12_chunk_0.all (fastRow3 decode 12) = true := by rfl
theorem all_12 : rows_12.all (checkRow3 decode 12) = true := by
  apply fastRows3_sound
  change (rows_12_chunk_0).all (fastRow3 decode 12) = true
  simp only [List.all_append, all_12_fast_0, Bool.true_and, Bool.and_true]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem keys_12 : rowKeys3 rows_12 = expected3 decode key W 12 := by decide
theorem rejected_12 : ∀ b c : Fin 40, Norm3 decode key 12 b c → (12,b,c) ∉ W → ¬ Covers (SignedK (decode ∘ tuple3 12 b c)) :=
  checkedShard3 decode key W 12 rows_12 all_12 keys_12
end Erdos934.AbelianSix.ProofData.D6_C40

/- UNCOMPILED. 15 exact stored missing-shift witnesses. -/
namespace Erdos934.AbelianSix.ProofData.D6_C40
def rows_13 : List (RejectRow3 40) := [⟨14,15,0,0,4⟩,⟨14,16,0,0,4⟩,⟨14,17,0,0,2⟩,⟨14,18,0,0,2⟩,⟨14,19,0,0,3⟩,⟨15,16,0,0,6⟩,⟨15,17,0,0,16⟩,⟨15,18,0,0,19⟩,⟨15,19,0,0,16⟩,⟨16,17,0,0,15⟩,⟨16,18,0,0,12⟩,⟨16,19,0,0,4⟩,⟨17,18,0,0,2⟩,⟨17,19,0,0,12⟩,⟨18,19,0,0,20⟩]
private def rows_13_chunk_0 : List (RejectRow3 40) := [⟨14,15,0,0,4⟩,⟨14,16,0,0,4⟩,⟨14,17,0,0,2⟩,⟨14,18,0,0,2⟩,⟨14,19,0,0,3⟩,⟨15,16,0,0,6⟩,⟨15,17,0,0,16⟩,⟨15,18,0,0,19⟩,⟨15,19,0,0,16⟩,⟨16,17,0,0,15⟩,⟨16,18,0,0,12⟩,⟨16,19,0,0,4⟩,⟨17,18,0,0,2⟩,⟨17,19,0,0,12⟩,⟨18,19,0,0,20⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem all_13_fast_0 : rows_13_chunk_0.all (fastRow3 decode 13) = true := by rfl
theorem all_13 : rows_13.all (checkRow3 decode 13) = true := by
  apply fastRows3_sound
  change (rows_13_chunk_0).all (fastRow3 decode 13) = true
  simp only [List.all_append, all_13_fast_0, Bool.true_and, Bool.and_true]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem keys_13 : rowKeys3 rows_13 = expected3 decode key W 13 := by decide
theorem rejected_13 : ∀ b c : Fin 40, Norm3 decode key 13 b c → (13,b,c) ∉ W → ¬ Covers (SignedK (decode ∘ tuple3 13 b c)) :=
  checkedShard3 decode key W 13 rows_13 all_13 keys_13
end Erdos934.AbelianSix.ProofData.D6_C40

/- UNCOMPILED. 10 exact stored missing-shift witnesses. -/
namespace Erdos934.AbelianSix.ProofData.D6_C40
def rows_14 : List (RejectRow3 40) := [⟨15,16,0,0,7⟩,⟨15,17,0,0,7⟩,⟨15,18,0,0,5⟩,⟨15,19,0,0,17⟩,⟨16,17,0,1,19⟩,⟨16,18,0,0,1⟩,⟨16,19,0,0,1⟩,⟨17,18,0,0,7⟩,⟨17,19,0,0,1⟩,⟨18,19,0,0,20⟩]
private def rows_14_chunk_0 : List (RejectRow3 40) := [⟨15,16,0,0,7⟩,⟨15,17,0,0,7⟩,⟨15,18,0,0,5⟩,⟨15,19,0,0,17⟩,⟨16,17,0,1,19⟩,⟨16,18,0,0,1⟩,⟨16,19,0,0,1⟩,⟨17,18,0,0,7⟩,⟨17,19,0,0,1⟩,⟨18,19,0,0,20⟩]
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
theorem rejected_14 : ∀ b c : Fin 40, Norm3 decode key 14 b c → (14,b,c) ∉ W → ¬ Covers (SignedK (decode ∘ tuple3 14 b c)) :=
  checkedShard3 decode key W 14 rows_14 all_14 keys_14
end Erdos934.AbelianSix.ProofData.D6_C40

/- UNCOMPILED. 6 exact stored missing-shift witnesses. -/
namespace Erdos934.AbelianSix.ProofData.D6_C40
def rows_15 : List (RejectRow3 40) := [⟨16,17,0,0,3⟩,⟨16,18,0,0,20⟩,⟨16,19,2,2,7⟩,⟨17,18,2,2,9⟩,⟨17,19,0,0,1⟩,⟨18,19,0,0,20⟩]
private def rows_15_chunk_0 : List (RejectRow3 40) := [⟨16,17,0,0,3⟩,⟨16,18,0,0,20⟩,⟨16,19,2,2,7⟩,⟨17,18,2,2,9⟩,⟨17,19,0,0,1⟩,⟨18,19,0,0,20⟩]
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
theorem rejected_15 : ∀ b c : Fin 40, Norm3 decode key 15 b c → (15,b,c) ∉ W → ¬ Covers (SignedK (decode ∘ tuple3 15 b c)) :=
  checkedShard3 decode key W 15 rows_15 all_15 keys_15
end Erdos934.AbelianSix.ProofData.D6_C40

/- UNCOMPILED. 3 exact stored missing-shift witnesses. -/
namespace Erdos934.AbelianSix.ProofData.D6_C40
def rows_16 : List (RejectRow3 40) := [⟨17,18,0,0,3⟩,⟨17,19,2,2,9⟩,⟨18,19,0,0,7⟩]
private def rows_16_chunk_0 : List (RejectRow3 40) := [⟨17,18,0,0,3⟩,⟨17,19,2,2,9⟩,⟨18,19,0,0,7⟩]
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
theorem rejected_16 : ∀ b c : Fin 40, Norm3 decode key 16 b c → (16,b,c) ∉ W → ¬ Covers (SignedK (decode ∘ tuple3 16 b c)) :=
  checkedShard3 decode key W 16 rows_16 all_16 keys_16
end Erdos934.AbelianSix.ProofData.D6_C40

/- UNCOMPILED. 1 exact stored missing-shift witnesses. -/
namespace Erdos934.AbelianSix.ProofData.D6_C40
def rows_17 : List (RejectRow3 40) := [⟨18,19,0,0,7⟩]
private def rows_17_chunk_0 : List (RejectRow3 40) := [⟨18,19,0,0,7⟩]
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
theorem rejected_17 : ∀ b c : Fin 40, Norm3 decode key 17 b c → (17,b,c) ∉ W → ¬ Covers (SignedK (decode ∘ tuple3 17 b c)) :=
  checkedShard3 decode key W 17 rows_17 all_17 keys_17
end Erdos934.AbelianSix.ProofData.D6_C40

