import FastReject
import Erdos934Cert.D6_C41_Base
/- UNCOMPILED. 21 exact stored missing-shift witnesses. -/
namespace Erdos934.AbelianSix.ProofData.D6_C41
def rows_13 : List (RejectRow3 41) := [⟨14,15,0,0,3⟩,⟨14,16,0,0,5⟩,⟨14,17,0,0,5⟩,⟨14,18,0,0,6⟩,⟨14,19,0,0,11⟩,⟨14,20,0,0,3⟩,⟨15,16,0,0,5⟩,⟨15,17,0,0,1⟩,⟨15,18,0,0,1⟩,⟨15,19,0,0,1⟩,⟨15,20,0,0,3⟩,⟨16,17,0,0,18⟩,⟨16,18,0,0,14⟩,⟨16,19,0,0,5⟩,⟨16,20,0,0,11⟩,⟨17,18,0,0,16⟩,⟨17,19,0,0,1⟩,⟨17,20,0,0,18⟩,⟨18,19,0,0,11⟩,⟨18,20,0,0,4⟩,⟨19,20,0,0,17⟩]
private def rows_13_chunk_0 : List (RejectRow3 41) := [⟨14,15,0,0,3⟩,⟨14,16,0,0,5⟩,⟨14,17,0,0,5⟩,⟨14,18,0,0,6⟩,⟨14,19,0,0,11⟩,⟨14,20,0,0,3⟩,⟨15,16,0,0,5⟩,⟨15,17,0,0,1⟩,⟨15,18,0,0,1⟩,⟨15,19,0,0,1⟩,⟨15,20,0,0,3⟩,⟨16,17,0,0,18⟩,⟨16,18,0,0,14⟩,⟨16,19,0,0,5⟩,⟨16,20,0,0,11⟩,⟨17,18,0,0,16⟩,⟨17,19,0,0,1⟩,⟨17,20,0,0,18⟩,⟨18,19,0,0,11⟩,⟨18,20,0,0,4⟩,⟨19,20,0,0,17⟩]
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
theorem rejected_13 : ∀ b c : Fin 41, Norm3 decode key 13 b c → (13,b,c) ∉ W → ¬ Covers (SignedK (decode ∘ tuple3 13 b c)) :=
  checkedShard3 decode key W 13 rows_13 all_13 keys_13
end Erdos934.AbelianSix.ProofData.D6_C41

/- UNCOMPILED. 15 exact stored missing-shift witnesses. -/
namespace Erdos934.AbelianSix.ProofData.D6_C41
def rows_14 : List (RejectRow3 41) := [⟨15,16,0,0,6⟩,⟨15,17,0,0,6⟩,⟨15,18,0,0,7⟩,⟨15,19,0,1,16⟩,⟨15,20,0,0,4⟩,⟨16,17,0,1,19⟩,⟨16,18,0,0,6⟩,⟨16,19,0,0,4⟩,⟨16,20,0,0,17⟩,⟨17,18,0,0,2⟩,⟨17,19,0,0,15⟩,⟨17,20,0,0,2⟩,⟨18,19,0,0,2⟩,⟨18,20,1,1,8⟩,⟨19,20,0,0,4⟩]
private def rows_14_chunk_0 : List (RejectRow3 41) := [⟨15,16,0,0,6⟩,⟨15,17,0,0,6⟩,⟨15,18,0,0,7⟩,⟨15,19,0,1,16⟩,⟨15,20,0,0,4⟩,⟨16,17,0,1,19⟩,⟨16,18,0,0,6⟩,⟨16,19,0,0,4⟩,⟨16,20,0,0,17⟩,⟨17,18,0,0,2⟩,⟨17,19,0,0,15⟩,⟨17,20,0,0,2⟩,⟨18,19,0,0,2⟩,⟨18,20,1,1,8⟩,⟨19,20,0,0,4⟩]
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
theorem rejected_14 : ∀ b c : Fin 41, Norm3 decode key 14 b c → (14,b,c) ∉ W → ¬ Covers (SignedK (decode ∘ tuple3 14 b c)) :=
  checkedShard3 decode key W 14 rows_14 all_14 keys_14
end Erdos934.AbelianSix.ProofData.D6_C41

/- UNCOMPILED. 10 exact stored missing-shift witnesses. -/
namespace Erdos934.AbelianSix.ProofData.D6_C41
def rows_15 : List (RejectRow3 41) := [⟨16,17,0,0,3⟩,⟨16,18,0,1,19⟩,⟨16,19,0,0,2⟩,⟨16,20,0,0,2⟩,⟨17,18,0,2,19⟩,⟨17,19,0,0,1⟩,⟨17,20,2,2,8⟩,⟨18,19,0,0,2⟩,⟨18,20,0,0,19⟩,⟨19,20,1,1,9⟩]
private def rows_15_chunk_0 : List (RejectRow3 41) := [⟨16,17,0,0,3⟩,⟨16,18,0,1,19⟩,⟨16,19,0,0,2⟩,⟨16,20,0,0,2⟩,⟨17,18,0,2,19⟩,⟨17,19,0,0,1⟩,⟨17,20,2,2,8⟩,⟨18,19,0,0,2⟩,⟨18,20,0,0,19⟩,⟨19,20,1,1,9⟩]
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
theorem rejected_15 : ∀ b c : Fin 41, Norm3 decode key 15 b c → (15,b,c) ∉ W → ¬ Covers (SignedK (decode ∘ tuple3 15 b c)) :=
  checkedShard3 decode key W 15 rows_15 all_15 keys_15
end Erdos934.AbelianSix.ProofData.D6_C41

/- UNCOMPILED. 6 exact stored missing-shift witnesses. -/
namespace Erdos934.AbelianSix.ProofData.D6_C41
def rows_16 : List (RejectRow3 41) := [⟨17,18,0,0,3⟩,⟨17,19,0,0,4⟩,⟨17,20,0,0,2⟩,⟨18,19,0,0,8⟩,⟨18,20,0,0,6⟩,⟨19,20,0,0,8⟩]
private def rows_16_chunk_0 : List (RejectRow3 41) := [⟨17,18,0,0,3⟩,⟨17,19,0,0,4⟩,⟨17,20,0,0,2⟩,⟨18,19,0,0,8⟩,⟨18,20,0,0,6⟩,⟨19,20,0,0,8⟩]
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
theorem rejected_16 : ∀ b c : Fin 41, Norm3 decode key 16 b c → (16,b,c) ∉ W → ¬ Covers (SignedK (decode ∘ tuple3 16 b c)) :=
  checkedShard3 decode key W 16 rows_16 all_16 keys_16
end Erdos934.AbelianSix.ProofData.D6_C41

/- UNCOMPILED. 3 exact stored missing-shift witnesses. -/
namespace Erdos934.AbelianSix.ProofData.D6_C41
def rows_17 : List (RejectRow3 41) := [⟨18,19,0,0,8⟩,⟨18,20,0,0,8⟩,⟨19,20,0,0,6⟩]
private def rows_17_chunk_0 : List (RejectRow3 41) := [⟨18,19,0,0,8⟩,⟨18,20,0,0,8⟩,⟨19,20,0,0,6⟩]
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
theorem rejected_17 : ∀ b c : Fin 41, Norm3 decode key 17 b c → (17,b,c) ∉ W → ¬ Covers (SignedK (decode ∘ tuple3 17 b c)) :=
  checkedShard3 decode key W 17 rows_17 all_17 keys_17
end Erdos934.AbelianSix.ProofData.D6_C41

/- UNCOMPILED. 1 exact stored missing-shift witnesses. -/
namespace Erdos934.AbelianSix.ProofData.D6_C41
def rows_18 : List (RejectRow3 41) := [⟨19,20,0,0,6⟩]
private def rows_18_chunk_0 : List (RejectRow3 41) := [⟨19,20,0,0,6⟩]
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
theorem rejected_18 : ∀ b c : Fin 41, Norm3 decode key 18 b c → (18,b,c) ∉ W → ¬ Covers (SignedK (decode ∘ tuple3 18 b c)) :=
  checkedShard3 decode key W 18 rows_18 all_18 keys_18
end Erdos934.AbelianSix.ProofData.D6_C41

