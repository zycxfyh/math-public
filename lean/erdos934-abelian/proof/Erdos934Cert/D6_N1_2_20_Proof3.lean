import KeyList
import Erdos934Cert.D6_N1_2_20_Base
/- UNCOMPILED. 21 exact stored missing-shift witnesses. -/
namespace Erdos934.AbelianSix.ProofData.D6_N1_2_20
def rows_12 : List (RejectRow3 40) := [⟨13,14,0,0,6⟩,⟨13,15,0,0,6⟩,⟨13,16,0,0,2⟩,⟨13,17,0,0,2⟩,⟨13,18,0,0,9⟩,⟨13,19,0,0,9⟩,⟨14,15,0,0,5⟩,⟨14,16,0,0,1⟩,⟨14,17,0,0,6⟩,⟨14,18,0,0,1⟩,⟨14,19,0,0,1⟩,⟨15,16,0,0,1⟩,⟨15,17,0,0,6⟩,⟨15,18,0,0,1⟩,⟨15,19,0,0,1⟩,⟨16,17,0,0,2⟩,⟨16,18,0,0,1⟩,⟨16,19,0,0,1⟩,⟨17,18,0,0,14⟩,⟨17,19,0,0,15⟩,⟨18,19,0,0,14⟩]
private def rows_12_chunk_0 : List (RejectRow3 40) := [⟨13,14,0,0,6⟩,⟨13,15,0,0,6⟩,⟨13,16,0,0,2⟩,⟨13,17,0,0,2⟩,⟨13,18,0,0,9⟩,⟨13,19,0,0,9⟩,⟨14,15,0,0,5⟩,⟨14,16,0,0,1⟩,⟨14,17,0,0,6⟩,⟨14,18,0,0,1⟩,⟨14,19,0,0,1⟩,⟨15,16,0,0,1⟩,⟨15,17,0,0,6⟩,⟨15,18,0,0,1⟩,⟨15,19,0,0,1⟩,⟨16,17,0,0,2⟩,⟨16,18,0,0,1⟩,⟨16,19,0,0,1⟩,⟨17,18,0,0,14⟩,⟨17,19,0,0,15⟩,⟨18,19,0,0,14⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem all_12_fast_0 : rows_12_chunk_0.all (fastRow3 decode 12) = true := by rfl
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem all_12 : rows_12.all (checkRow3 decode 12) = true := by
  apply fastRows3_sound
  change (rows_12_chunk_0).all (fastRow3 decode 12) = true
  simp only [List.all_append, all_12_fast_0, Bool.true_and, Bool.and_true]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem keys_12 : rowKeys3 rows_12 = expected3 decode key W 12 :=
  keysFromList3_sound decode key W 12 rows_12 (by rfl)
theorem rejected_12 : ∀ b c : Fin 40, Norm3 decode key 12 b c → (12,b,c) ∉ W → ¬ Covers (SignedK (decode ∘ tuple3 12 b c)) :=
  checkedShard3 decode key W 12 rows_12 all_12 keys_12
end Erdos934.AbelianSix.ProofData.D6_N1_2_20

/- UNCOMPILED. 15 exact stored missing-shift witnesses. -/
namespace Erdos934.AbelianSix.ProofData.D6_N1_2_20
def rows_13 : List (RejectRow3 40) := [⟨14,15,0,0,4⟩,⟨14,16,0,0,4⟩,⟨14,17,0,0,6⟩,⟨14,18,0,0,19⟩,⟨14,19,0,0,11⟩,⟨15,16,0,0,4⟩,⟨15,17,0,0,6⟩,⟨15,18,0,0,10⟩,⟨15,19,0,0,18⟩,⟨16,17,0,0,2⟩,⟨16,18,0,0,1⟩,⟨16,19,0,0,1⟩,⟨17,18,0,0,15⟩,⟨17,19,0,0,14⟩,⟨18,19,0,0,14⟩]
private def rows_13_chunk_0 : List (RejectRow3 40) := [⟨14,15,0,0,4⟩,⟨14,16,0,0,4⟩,⟨14,17,0,0,6⟩,⟨14,18,0,0,19⟩,⟨14,19,0,0,11⟩,⟨15,16,0,0,4⟩,⟨15,17,0,0,6⟩,⟨15,18,0,0,10⟩,⟨15,19,0,0,18⟩,⟨16,17,0,0,2⟩,⟨16,18,0,0,1⟩,⟨16,19,0,0,1⟩,⟨17,18,0,0,15⟩,⟨17,19,0,0,14⟩,⟨18,19,0,0,14⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem all_13_fast_0 : rows_13_chunk_0.all (fastRow3 decode 13) = true := by rfl
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem all_13 : rows_13.all (checkRow3 decode 13) = true := by
  apply fastRows3_sound
  change (rows_13_chunk_0).all (fastRow3 decode 13) = true
  simp only [List.all_append, all_13_fast_0, Bool.true_and, Bool.and_true]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem keys_13 : rowKeys3 rows_13 = expected3 decode key W 13 :=
  keysFromList3_sound decode key W 13 rows_13 (by rfl)
theorem rejected_13 : ∀ b c : Fin 40, Norm3 decode key 13 b c → (13,b,c) ∉ W → ¬ Covers (SignedK (decode ∘ tuple3 13 b c)) :=
  checkedShard3 decode key W 13 rows_13 all_13 keys_13
end Erdos934.AbelianSix.ProofData.D6_N1_2_20

/- UNCOMPILED. 10 exact stored missing-shift witnesses. -/
namespace Erdos934.AbelianSix.ProofData.D6_N1_2_20
def rows_14 : List (RejectRow3 40) := [⟨15,16,0,0,7⟩,⟨15,17,0,0,7⟩,⟨15,18,0,0,16⟩,⟨15,19,0,0,16⟩,⟨16,17,0,0,20⟩,⟨16,18,0,0,1⟩,⟨16,19,0,0,1⟩,⟨17,18,0,0,1⟩,⟨17,19,0,0,1⟩,⟨18,19,0,0,3⟩]
private def rows_14_chunk_0 : List (RejectRow3 40) := [⟨15,16,0,0,7⟩,⟨15,17,0,0,7⟩,⟨15,18,0,0,16⟩,⟨15,19,0,0,16⟩,⟨16,17,0,0,20⟩,⟨16,18,0,0,1⟩,⟨16,19,0,0,1⟩,⟨17,18,0,0,1⟩,⟨17,19,0,0,1⟩,⟨18,19,0,0,3⟩]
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
theorem rejected_14 : ∀ b c : Fin 40, Norm3 decode key 14 b c → (14,b,c) ∉ W → ¬ Covers (SignedK (decode ∘ tuple3 14 b c)) :=
  checkedShard3 decode key W 14 rows_14 all_14 keys_14
end Erdos934.AbelianSix.ProofData.D6_N1_2_20

/- UNCOMPILED. 6 exact stored missing-shift witnesses. -/
namespace Erdos934.AbelianSix.ProofData.D6_N1_2_20
def rows_15 : List (RejectRow3 40) := [⟨16,17,0,0,20⟩,⟨16,18,0,0,1⟩,⟨16,19,0,0,1⟩,⟨17,18,0,0,1⟩,⟨17,19,0,0,1⟩,⟨18,19,0,0,2⟩]
private def rows_15_chunk_0 : List (RejectRow3 40) := [⟨16,17,0,0,20⟩,⟨16,18,0,0,1⟩,⟨16,19,0,0,1⟩,⟨17,18,0,0,1⟩,⟨17,19,0,0,1⟩,⟨18,19,0,0,2⟩]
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
theorem rejected_15 : ∀ b c : Fin 40, Norm3 decode key 15 b c → (15,b,c) ∉ W → ¬ Covers (SignedK (decode ∘ tuple3 15 b c)) :=
  checkedShard3 decode key W 15 rows_15 all_15 keys_15
end Erdos934.AbelianSix.ProofData.D6_N1_2_20

/- UNCOMPILED. 3 exact stored missing-shift witnesses. -/
namespace Erdos934.AbelianSix.ProofData.D6_N1_2_20
def rows_16 : List (RejectRow3 40) := [⟨17,18,0,0,5⟩,⟨17,19,0,0,5⟩,⟨18,19,0,0,9⟩]
private def rows_16_chunk_0 : List (RejectRow3 40) := [⟨17,18,0,0,5⟩,⟨17,19,0,0,5⟩,⟨18,19,0,0,9⟩]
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
theorem rejected_16 : ∀ b c : Fin 40, Norm3 decode key 16 b c → (16,b,c) ∉ W → ¬ Covers (SignedK (decode ∘ tuple3 16 b c)) :=
  checkedShard3 decode key W 16 rows_16 all_16 keys_16
end Erdos934.AbelianSix.ProofData.D6_N1_2_20

/- UNCOMPILED. 1 exact stored missing-shift witnesses. -/
namespace Erdos934.AbelianSix.ProofData.D6_N1_2_20
def rows_17 : List (RejectRow3 40) := [⟨18,19,1,1,9⟩]
private def rows_17_chunk_0 : List (RejectRow3 40) := [⟨18,19,1,1,9⟩]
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
theorem rejected_17 : ∀ b c : Fin 40, Norm3 decode key 17 b c → (17,b,c) ∉ W → ¬ Covers (SignedK (decode ∘ tuple3 17 b c)) :=
  checkedShard3 decode key W 17 rows_17 all_17 keys_17
end Erdos934.AbelianSix.ProofData.D6_N1_2_20

