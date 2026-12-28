import KeyList
import Erdos934Cert.D6_N1_2_22_Base
/- UNCOMPILED. 21 exact stored missing-shift witnesses. -/
namespace Erdos934.AbelianSix.ProofData.D6_N1_2_22
def rows_14 : List (RejectRow3 44) := [⟨15,16,0,0,4⟩,⟨15,17,0,0,4⟩,⟨15,18,0,0,7⟩,⟨15,19,0,0,7⟩,⟨15,20,0,0,12⟩,⟨15,21,0,0,12⟩,⟨16,17,0,0,4⟩,⟨16,18,0,0,1⟩,⟨16,19,0,0,1⟩,⟨16,20,0,0,1⟩,⟨16,21,0,0,1⟩,⟨17,18,0,0,7⟩,⟨17,19,0,0,7⟩,⟨17,20,0,0,21⟩,⟨17,21,0,0,19⟩,⟨18,19,0,0,17⟩,⟨18,20,0,0,1⟩,⟨18,21,0,0,1⟩,⟨19,20,0,0,1⟩,⟨19,21,0,0,1⟩,⟨20,21,0,0,3⟩]
private def rows_14_chunk_0 : List (RejectRow3 44) := [⟨15,16,0,0,4⟩,⟨15,17,0,0,4⟩,⟨15,18,0,0,7⟩,⟨15,19,0,0,7⟩,⟨15,20,0,0,12⟩,⟨15,21,0,0,12⟩,⟨16,17,0,0,4⟩,⟨16,18,0,0,1⟩,⟨16,19,0,0,1⟩,⟨16,20,0,0,1⟩,⟨16,21,0,0,1⟩,⟨17,18,0,0,7⟩,⟨17,19,0,0,7⟩,⟨17,20,0,0,21⟩,⟨17,21,0,0,19⟩,⟨18,19,0,0,17⟩,⟨18,20,0,0,1⟩,⟨18,21,0,0,1⟩,⟨19,20,0,0,1⟩,⟨19,21,0,0,1⟩,⟨20,21,0,0,3⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem all_14_fast_0 : rows_14_chunk_0.all (fastRow3 decode 14) = true := by rfl
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem all_14 : rows_14.all (checkRow3 decode 14) = true := by
  apply fastRows3_sound
  change (rows_14_chunk_0).all (fastRow3 decode 14) = true
  simp only [List.all_append, all_14_fast_0, Bool.true_and, Bool.and_true]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem keys_14 : rowKeys3 rows_14 = expected3 decode key W 14 :=
  keysFromList3_sound decode key W 14 rows_14 (by rfl)
theorem rejected_14 : ∀ b c : Fin 44, Norm3 decode key 14 b c → (14,b,c) ∉ W → ¬ Covers (SignedK (decode ∘ tuple3 14 b c)) :=
  checkedShard3 decode key W 14 rows_14 all_14 keys_14
end Erdos934.AbelianSix.ProofData.D6_N1_2_22

/- UNCOMPILED. 15 exact stored missing-shift witnesses. -/
namespace Erdos934.AbelianSix.ProofData.D6_N1_2_22
def rows_15 : List (RejectRow3 44) := [⟨16,17,0,0,4⟩,⟨16,18,0,0,1⟩,⟨16,19,0,0,1⟩,⟨16,20,0,0,1⟩,⟨16,21,0,0,1⟩,⟨17,18,0,0,6⟩,⟨17,19,0,0,6⟩,⟨17,20,0,0,21⟩,⟨17,21,0,0,18⟩,⟨18,19,0,0,17⟩,⟨18,20,0,0,1⟩,⟨18,21,0,0,1⟩,⟨19,20,0,0,1⟩,⟨19,21,0,0,1⟩,⟨20,21,0,0,2⟩]
private def rows_15_chunk_0 : List (RejectRow3 44) := [⟨16,17,0,0,4⟩,⟨16,18,0,0,1⟩,⟨16,19,0,0,1⟩,⟨16,20,0,0,1⟩,⟨16,21,0,0,1⟩,⟨17,18,0,0,6⟩,⟨17,19,0,0,6⟩,⟨17,20,0,0,21⟩,⟨17,21,0,0,18⟩,⟨18,19,0,0,17⟩,⟨18,20,0,0,1⟩,⟨18,21,0,0,1⟩,⟨19,20,0,0,1⟩,⟨19,21,0,0,1⟩,⟨20,21,0,0,2⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem all_15_fast_0 : rows_15_chunk_0.all (fastRow3 decode 15) = true := by rfl
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem all_15 : rows_15.all (checkRow3 decode 15) = true := by
  apply fastRows3_sound
  change (rows_15_chunk_0).all (fastRow3 decode 15) = true
  simp only [List.all_append, all_15_fast_0, Bool.true_and, Bool.and_true]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem keys_15 : rowKeys3 rows_15 = expected3 decode key W 15 :=
  keysFromList3_sound decode key W 15 rows_15 (by rfl)
theorem rejected_15 : ∀ b c : Fin 44, Norm3 decode key 15 b c → (15,b,c) ∉ W → ¬ Covers (SignedK (decode ∘ tuple3 15 b c)) :=
  checkedShard3 decode key W 15 rows_15 all_15 keys_15
end Erdos934.AbelianSix.ProofData.D6_N1_2_22

/- UNCOMPILED. 10 exact stored missing-shift witnesses. -/
namespace Erdos934.AbelianSix.ProofData.D6_N1_2_22
def rows_16 : List (RejectRow3 44) := [⟨17,18,0,0,9⟩,⟨17,19,0,0,9⟩,⟨17,20,0,0,2⟩,⟨17,21,0,0,2⟩,⟨18,19,0,0,5⟩,⟨18,20,0,0,1⟩,⟨18,21,0,0,1⟩,⟨19,20,0,0,1⟩,⟨19,21,0,0,1⟩,⟨20,21,0,0,2⟩]
private def rows_16_chunk_0 : List (RejectRow3 44) := [⟨17,18,0,0,9⟩,⟨17,19,0,0,9⟩,⟨17,20,0,0,2⟩,⟨17,21,0,0,2⟩,⟨18,19,0,0,5⟩,⟨18,20,0,0,1⟩,⟨18,21,0,0,1⟩,⟨19,20,0,0,1⟩,⟨19,21,0,0,1⟩,⟨20,21,0,0,2⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem all_16_fast_0 : rows_16_chunk_0.all (fastRow3 decode 16) = true := by rfl
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem all_16 : rows_16.all (checkRow3 decode 16) = true := by
  apply fastRows3_sound
  change (rows_16_chunk_0).all (fastRow3 decode 16) = true
  simp only [List.all_append, all_16_fast_0, Bool.true_and, Bool.and_true]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem keys_16 : rowKeys3 rows_16 = expected3 decode key W 16 :=
  keysFromList3_sound decode key W 16 rows_16 (by rfl)
theorem rejected_16 : ∀ b c : Fin 44, Norm3 decode key 16 b c → (16,b,c) ∉ W → ¬ Covers (SignedK (decode ∘ tuple3 16 b c)) :=
  checkedShard3 decode key W 16 rows_16 all_16 keys_16
end Erdos934.AbelianSix.ProofData.D6_N1_2_22

/- UNCOMPILED. 6 exact stored missing-shift witnesses. -/
namespace Erdos934.AbelianSix.ProofData.D6_N1_2_22
def rows_17 : List (RejectRow3 44) := [⟨18,19,0,0,4⟩,⟨18,20,0,0,1⟩,⟨18,21,0,0,1⟩,⟨19,20,0,0,1⟩,⟨19,21,0,0,1⟩,⟨20,21,0,0,2⟩]
private def rows_17_chunk_0 : List (RejectRow3 44) := [⟨18,19,0,0,4⟩,⟨18,20,0,0,1⟩,⟨18,21,0,0,1⟩,⟨19,20,0,0,1⟩,⟨19,21,0,0,1⟩,⟨20,21,0,0,2⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem all_17_fast_0 : rows_17_chunk_0.all (fastRow3 decode 17) = true := by rfl
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem all_17 : rows_17.all (checkRow3 decode 17) = true := by
  apply fastRows3_sound
  change (rows_17_chunk_0).all (fastRow3 decode 17) = true
  simp only [List.all_append, all_17_fast_0, Bool.true_and, Bool.and_true]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem keys_17 : rowKeys3 rows_17 = expected3 decode key W 17 :=
  keysFromList3_sound decode key W 17 rows_17 (by rfl)
theorem rejected_17 : ∀ b c : Fin 44, Norm3 decode key 17 b c → (17,b,c) ∉ W → ¬ Covers (SignedK (decode ∘ tuple3 17 b c)) :=
  checkedShard3 decode key W 17 rows_17 all_17 keys_17
end Erdos934.AbelianSix.ProofData.D6_N1_2_22

/- UNCOMPILED. 3 exact stored missing-shift witnesses. -/
namespace Erdos934.AbelianSix.ProofData.D6_N1_2_22
def rows_18 : List (RejectRow3 44) := [⟨19,20,0,0,5⟩,⟨19,21,0,0,5⟩,⟨20,21,0,0,9⟩]
private def rows_18_chunk_0 : List (RejectRow3 44) := [⟨19,20,0,0,5⟩,⟨19,21,0,0,5⟩,⟨20,21,0,0,9⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem all_18_fast_0 : rows_18_chunk_0.all (fastRow3 decode 18) = true := by rfl
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem all_18 : rows_18.all (checkRow3 decode 18) = true := by
  apply fastRows3_sound
  change (rows_18_chunk_0).all (fastRow3 decode 18) = true
  simp only [List.all_append, all_18_fast_0, Bool.true_and, Bool.and_true]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem keys_18 : rowKeys3 rows_18 = expected3 decode key W 18 :=
  keysFromList3_sound decode key W 18 rows_18 (by rfl)
theorem rejected_18 : ∀ b c : Fin 44, Norm3 decode key 18 b c → (18,b,c) ∉ W → ¬ Covers (SignedK (decode ∘ tuple3 18 b c)) :=
  checkedShard3 decode key W 18 rows_18 all_18 keys_18
end Erdos934.AbelianSix.ProofData.D6_N1_2_22

/- UNCOMPILED. 1 exact stored missing-shift witnesses. -/
namespace Erdos934.AbelianSix.ProofData.D6_N1_2_22
def rows_19 : List (RejectRow3 44) := [⟨20,21,0,0,9⟩]
private def rows_19_chunk_0 : List (RejectRow3 44) := [⟨20,21,0,0,9⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem all_19_fast_0 : rows_19_chunk_0.all (fastRow3 decode 19) = true := by rfl
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem all_19 : rows_19.all (checkRow3 decode 19) = true := by
  apply fastRows3_sound
  change (rows_19_chunk_0).all (fastRow3 decode 19) = true
  simp only [List.all_append, all_19_fast_0, Bool.true_and, Bool.and_true]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem keys_19 : rowKeys3 rows_19 = expected3 decode key W 19 :=
  keysFromList3_sound decode key W 19 rows_19 (by rfl)
theorem rejected_19 : ∀ b c : Fin 44, Norm3 decode key 19 b c → (19,b,c) ∉ W → ¬ Covers (SignedK (decode ∘ tuple3 19 b c)) :=
  checkedShard3 decode key W 19 rows_19 all_19 keys_19
end Erdos934.AbelianSix.ProofData.D6_N1_2_22

