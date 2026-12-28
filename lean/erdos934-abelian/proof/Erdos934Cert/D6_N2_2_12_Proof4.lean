import KeyList
import Erdos934Cert.D6_N2_2_12_Base
/- UNCOMPILED. 21 exact stored missing-shift witnesses. -/
namespace Erdos934.AbelianSix.ProofData.D6_N2_2_12
def rows_16 : List (RejectRow3 48) := [⟨17,18,0,0,4⟩,⟨17,19,0,0,4⟩,⟨17,20,0,0,2⟩,⟨17,21,0,0,2⟩,⟨17,22,0,0,2⟩,⟨17,23,0,0,2⟩,⟨18,19,0,0,4⟩,⟨18,20,0,0,1⟩,⟨18,21,0,0,1⟩,⟨18,22,0,0,1⟩,⟨18,23,0,0,1⟩,⟨19,20,0,0,1⟩,⟨19,21,0,0,1⟩,⟨19,22,0,0,1⟩,⟨19,23,0,0,1⟩,⟨20,21,0,0,2⟩,⟨20,22,0,0,1⟩,⟨20,23,0,0,1⟩,⟨21,22,0,0,1⟩,⟨21,23,0,0,1⟩,⟨22,23,0,0,2⟩]
private def rows_16_chunk_0 : List (RejectRow3 48) := [⟨17,18,0,0,4⟩,⟨17,19,0,0,4⟩,⟨17,20,0,0,2⟩,⟨17,21,0,0,2⟩,⟨17,22,0,0,2⟩,⟨17,23,0,0,2⟩,⟨18,19,0,0,4⟩,⟨18,20,0,0,1⟩,⟨18,21,0,0,1⟩,⟨18,22,0,0,1⟩,⟨18,23,0,0,1⟩,⟨19,20,0,0,1⟩,⟨19,21,0,0,1⟩,⟨19,22,0,0,1⟩,⟨19,23,0,0,1⟩,⟨20,21,0,0,2⟩,⟨20,22,0,0,1⟩,⟨20,23,0,0,1⟩,⟨21,22,0,0,1⟩,⟨21,23,0,0,1⟩,⟨22,23,0,0,2⟩]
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
theorem rejected_16 : ∀ b c : Fin 48, Norm3 decode key 16 b c → (16,b,c) ∉ W → ¬ Covers (SignedK (decode ∘ tuple3 16 b c)) :=
  checkedShard3 decode key W 16 rows_16 all_16 keys_16
end Erdos934.AbelianSix.ProofData.D6_N2_2_12

/- UNCOMPILED. 15 exact stored missing-shift witnesses. -/
namespace Erdos934.AbelianSix.ProofData.D6_N2_2_12
def rows_17 : List (RejectRow3 48) := [⟨18,19,0,0,4⟩,⟨18,20,0,0,10⟩,⟨18,21,0,0,10⟩,⟨18,22,0,0,10⟩,⟨18,23,0,0,10⟩,⟨19,20,0,0,10⟩,⟨19,21,0,0,10⟩,⟨19,22,0,0,10⟩,⟨19,23,0,0,10⟩,⟨20,21,0,0,2⟩,⟨20,22,0,0,3⟩,⟨20,23,0,0,2⟩,⟨21,22,0,0,2⟩,⟨21,23,0,0,3⟩,⟨22,23,0,0,2⟩]
private def rows_17_chunk_0 : List (RejectRow3 48) := [⟨18,19,0,0,4⟩,⟨18,20,0,0,10⟩,⟨18,21,0,0,10⟩,⟨18,22,0,0,10⟩,⟨18,23,0,0,10⟩,⟨19,20,0,0,10⟩,⟨19,21,0,0,10⟩,⟨19,22,0,0,10⟩,⟨19,23,0,0,10⟩,⟨20,21,0,0,2⟩,⟨20,22,0,0,3⟩,⟨20,23,0,0,2⟩,⟨21,22,0,0,2⟩,⟨21,23,0,0,3⟩,⟨22,23,0,0,2⟩]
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
theorem rejected_17 : ∀ b c : Fin 48, Norm3 decode key 17 b c → (17,b,c) ∉ W → ¬ Covers (SignedK (decode ∘ tuple3 17 b c)) :=
  checkedShard3 decode key W 17 rows_17 all_17 keys_17
end Erdos934.AbelianSix.ProofData.D6_N2_2_12

/- UNCOMPILED. 10 exact stored missing-shift witnesses. -/
namespace Erdos934.AbelianSix.ProofData.D6_N2_2_12
def rows_18 : List (RejectRow3 48) := [⟨19,20,0,0,9⟩,⟨19,21,0,0,9⟩,⟨19,22,0,0,9⟩,⟨19,23,0,0,9⟩,⟨20,21,0,0,3⟩,⟨20,22,0,0,1⟩,⟨20,23,0,0,1⟩,⟨21,22,0,0,1⟩,⟨21,23,0,0,1⟩,⟨22,23,0,0,3⟩]
private def rows_18_chunk_0 : List (RejectRow3 48) := [⟨19,20,0,0,9⟩,⟨19,21,0,0,9⟩,⟨19,22,0,0,9⟩,⟨19,23,0,0,9⟩,⟨20,21,0,0,3⟩,⟨20,22,0,0,1⟩,⟨20,23,0,0,1⟩,⟨21,22,0,0,1⟩,⟨21,23,0,0,1⟩,⟨22,23,0,0,3⟩]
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
theorem rejected_18 : ∀ b c : Fin 48, Norm3 decode key 18 b c → (18,b,c) ∉ W → ¬ Covers (SignedK (decode ∘ tuple3 18 b c)) :=
  checkedShard3 decode key W 18 rows_18 all_18 keys_18
end Erdos934.AbelianSix.ProofData.D6_N2_2_12

/- UNCOMPILED. 6 exact stored missing-shift witnesses. -/
namespace Erdos934.AbelianSix.ProofData.D6_N2_2_12
def rows_19 : List (RejectRow3 48) := [⟨20,21,0,0,2⟩,⟨20,22,0,0,1⟩,⟨20,23,0,0,1⟩,⟨21,22,0,0,1⟩,⟨21,23,0,0,1⟩,⟨22,23,0,0,2⟩]
private def rows_19_chunk_0 : List (RejectRow3 48) := [⟨20,21,0,0,2⟩,⟨20,22,0,0,1⟩,⟨20,23,0,0,1⟩,⟨21,22,0,0,1⟩,⟨21,23,0,0,1⟩,⟨22,23,0,0,2⟩]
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
theorem rejected_19 : ∀ b c : Fin 48, Norm3 decode key 19 b c → (19,b,c) ∉ W → ¬ Covers (SignedK (decode ∘ tuple3 19 b c)) :=
  checkedShard3 decode key W 19 rows_19 all_19 keys_19
end Erdos934.AbelianSix.ProofData.D6_N2_2_12

/- UNCOMPILED. 3 exact stored missing-shift witnesses. -/
namespace Erdos934.AbelianSix.ProofData.D6_N2_2_12
def rows_20 : List (RejectRow3 48) := [⟨21,22,0,0,4⟩,⟨21,23,0,0,4⟩,⟨22,23,0,0,4⟩]
private def rows_20_chunk_0 : List (RejectRow3 48) := [⟨21,22,0,0,4⟩,⟨21,23,0,0,4⟩,⟨22,23,0,0,4⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem all_20_fast_0 : rows_20_chunk_0.all (fastRow3 decode 20) = true := by rfl
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem all_20 : rows_20.all (checkRow3 decode 20) = true := by
  apply fastRows3_sound
  change (rows_20_chunk_0).all (fastRow3 decode 20) = true
  simp only [List.all_append, all_20_fast_0, Bool.true_and, Bool.and_true]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem keys_20 : rowKeys3 rows_20 = expected3 decode key W 20 :=
  keysFromList3_sound decode key W 20 rows_20 (by rfl)
theorem rejected_20 : ∀ b c : Fin 48, Norm3 decode key 20 b c → (20,b,c) ∉ W → ¬ Covers (SignedK (decode ∘ tuple3 20 b c)) :=
  checkedShard3 decode key W 20 rows_20 all_20 keys_20
end Erdos934.AbelianSix.ProofData.D6_N2_2_12

/- UNCOMPILED. 1 exact stored missing-shift witnesses. -/
namespace Erdos934.AbelianSix.ProofData.D6_N2_2_12
def rows_21 : List (RejectRow3 48) := [⟨22,23,0,0,4⟩]
private def rows_21_chunk_0 : List (RejectRow3 48) := [⟨22,23,0,0,4⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem all_21_fast_0 : rows_21_chunk_0.all (fastRow3 decode 21) = true := by rfl
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem all_21 : rows_21.all (checkRow3 decode 21) = true := by
  apply fastRows3_sound
  change (rows_21_chunk_0).all (fastRow3 decode 21) = true
  simp only [List.all_append, all_21_fast_0, Bool.true_and, Bool.and_true]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem keys_21 : rowKeys3 rows_21 = expected3 decode key W 21 :=
  keysFromList3_sound decode key W 21 rows_21 (by rfl)
theorem rejected_21 : ∀ b c : Fin 48, Norm3 decode key 21 b c → (21,b,c) ∉ W → ¬ Covers (SignedK (decode ∘ tuple3 21 b c)) :=
  checkedShard3 decode key W 21 rows_21 all_21 keys_21
end Erdos934.AbelianSix.ProofData.D6_N2_2_12

