import KeyList
import Erdos934Cert.D6_N1_5_10_Base
/- UNCOMPILED. 21 exact stored missing-shift witnesses. -/
namespace Erdos934.AbelianSix.ProofData.D6_N1_5_10
def rows_19 : List (RejectRow3 50) := [⟨20,21,0,0,11⟩,⟨20,22,0,0,1⟩,⟨20,23,0,0,11⟩,⟨20,24,0,0,21⟩,⟨20,26,0,0,1⟩,⟨20,27,0,0,17⟩,⟨21,22,0,0,2⟩,⟨21,23,0,0,20⟩,⟨21,24,0,0,11⟩,⟨21,26,0,0,18⟩,⟨21,27,0,0,2⟩,⟨22,23,0,0,2⟩,⟨22,24,0,0,1⟩,⟨22,26,0,0,1⟩,⟨22,27,0,0,2⟩,⟨23,24,0,0,11⟩,⟨23,26,0,0,15⟩,⟨23,27,0,0,2⟩,⟨24,26,0,0,1⟩,⟨24,27,0,0,16⟩,⟨26,27,0,0,11⟩]
private def rows_19_chunk_0 : List (RejectRow3 50) := [⟨20,21,0,0,11⟩,⟨20,22,0,0,1⟩,⟨20,23,0,0,11⟩,⟨20,24,0,0,21⟩,⟨20,26,0,0,1⟩,⟨20,27,0,0,17⟩,⟨21,22,0,0,2⟩,⟨21,23,0,0,20⟩,⟨21,24,0,0,11⟩,⟨21,26,0,0,18⟩,⟨21,27,0,0,2⟩,⟨22,23,0,0,2⟩,⟨22,24,0,0,1⟩,⟨22,26,0,0,1⟩,⟨22,27,0,0,2⟩,⟨23,24,0,0,11⟩,⟨23,26,0,0,15⟩,⟨23,27,0,0,2⟩,⟨24,26,0,0,1⟩,⟨24,27,0,0,16⟩,⟨26,27,0,0,11⟩]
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
theorem rejected_19 : ∀ b c : Fin 50, Norm3 decode key 19 b c → (19,b,c) ∉ W → ¬ Covers (SignedK (decode ∘ tuple3 19 b c)) :=
  checkedShard3 decode key W 19 rows_19 all_19 keys_19
end Erdos934.AbelianSix.ProofData.D6_N1_5_10

/- UNCOMPILED. 15 exact stored missing-shift witnesses. -/
namespace Erdos934.AbelianSix.ProofData.D6_N1_5_10
def rows_20 : List (RejectRow3 50) := [⟨21,22,0,0,5⟩,⟨21,23,0,0,5⟩,⟨21,24,0,0,5⟩,⟨21,26,0,0,7⟩,⟨21,27,0,0,2⟩,⟨22,23,0,0,5⟩,⟨22,24,0,0,5⟩,⟨22,26,0,0,1⟩,⟨22,27,0,0,9⟩,⟨23,24,0,0,5⟩,⟨23,26,0,0,1⟩,⟨23,27,0,0,6⟩,⟨24,26,0,0,8⟩,⟨24,27,0,0,2⟩,⟨26,27,0,0,5⟩]
private def rows_20_chunk_0 : List (RejectRow3 50) := [⟨21,22,0,0,5⟩,⟨21,23,0,0,5⟩,⟨21,24,0,0,5⟩,⟨21,26,0,0,7⟩,⟨21,27,0,0,2⟩,⟨22,23,0,0,5⟩,⟨22,24,0,0,5⟩,⟨22,26,0,0,1⟩,⟨22,27,0,0,9⟩,⟨23,24,0,0,5⟩,⟨23,26,0,0,1⟩,⟨23,27,0,0,6⟩,⟨24,26,0,0,8⟩,⟨24,27,0,0,2⟩,⟨26,27,0,0,5⟩]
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
theorem rejected_20 : ∀ b c : Fin 50, Norm3 decode key 20 b c → (20,b,c) ∉ W → ¬ Covers (SignedK (decode ∘ tuple3 20 b c)) :=
  checkedShard3 decode key W 20 rows_20 all_20 keys_20
end Erdos934.AbelianSix.ProofData.D6_N1_5_10

/- UNCOMPILED. 10 exact stored missing-shift witnesses. -/
namespace Erdos934.AbelianSix.ProofData.D6_N1_5_10
def rows_21 : List (RejectRow3 50) := [⟨22,23,0,0,5⟩,⟨22,24,0,0,5⟩,⟨22,26,0,0,6⟩,⟨22,27,0,0,2⟩,⟨23,24,0,0,5⟩,⟨23,26,0,0,1⟩,⟨23,27,0,0,8⟩,⟨24,26,0,0,1⟩,⟨24,27,0,0,5⟩,⟨26,27,0,0,9⟩]
private def rows_21_chunk_0 : List (RejectRow3 50) := [⟨22,23,0,0,5⟩,⟨22,24,0,0,5⟩,⟨22,26,0,0,6⟩,⟨22,27,0,0,2⟩,⟨23,24,0,0,5⟩,⟨23,26,0,0,1⟩,⟨23,27,0,0,8⟩,⟨24,26,0,0,1⟩,⟨24,27,0,0,5⟩,⟨26,27,0,0,9⟩]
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
theorem rejected_21 : ∀ b c : Fin 50, Norm3 decode key 21 b c → (21,b,c) ∉ W → ¬ Covers (SignedK (decode ∘ tuple3 21 b c)) :=
  checkedShard3 decode key W 21 rows_21 all_21 keys_21
end Erdos934.AbelianSix.ProofData.D6_N1_5_10

/- UNCOMPILED. 6 exact stored missing-shift witnesses. -/
namespace Erdos934.AbelianSix.ProofData.D6_N1_5_10
def rows_22 : List (RejectRow3 50) := [⟨23,24,0,0,5⟩,⟨23,26,0,0,5⟩,⟨23,27,0,0,2⟩,⟨24,26,0,0,1⟩,⟨24,27,0,0,7⟩,⟨26,27,0,0,8⟩]
private def rows_22_chunk_0 : List (RejectRow3 50) := [⟨23,24,0,0,5⟩,⟨23,26,0,0,5⟩,⟨23,27,0,0,2⟩,⟨24,26,0,0,1⟩,⟨24,27,0,0,7⟩,⟨26,27,0,0,8⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem all_22_fast_0 : rows_22_chunk_0.all (fastRow3 decode 22) = true := by rfl
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem all_22 : rows_22.all (checkRow3 decode 22) = true := by
  apply fastRows3_sound
  change (rows_22_chunk_0).all (fastRow3 decode 22) = true
  simp only [List.all_append, all_22_fast_0, Bool.true_and, Bool.and_true]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem keys_22 : rowKeys3 rows_22 = expected3 decode key W 22 :=
  keysFromList3_sound decode key W 22 rows_22 (by rfl)
theorem rejected_22 : ∀ b c : Fin 50, Norm3 decode key 22 b c → (22,b,c) ∉ W → ¬ Covers (SignedK (decode ∘ tuple3 22 b c)) :=
  checkedShard3 decode key W 22 rows_22 all_22 keys_22
end Erdos934.AbelianSix.ProofData.D6_N1_5_10

/- UNCOMPILED. 3 exact stored missing-shift witnesses. -/
namespace Erdos934.AbelianSix.ProofData.D6_N1_5_10
def rows_23 : List (RejectRow3 50) := [⟨24,26,0,0,9⟩,⟨24,27,0,0,2⟩,⟨26,27,0,0,7⟩]
private def rows_23_chunk_0 : List (RejectRow3 50) := [⟨24,26,0,0,9⟩,⟨24,27,0,0,2⟩,⟨26,27,0,0,7⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem all_23_fast_0 : rows_23_chunk_0.all (fastRow3 decode 23) = true := by rfl
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem all_23 : rows_23.all (checkRow3 decode 23) = true := by
  apply fastRows3_sound
  change (rows_23_chunk_0).all (fastRow3 decode 23) = true
  simp only [List.all_append, all_23_fast_0, Bool.true_and, Bool.and_true]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem keys_23 : rowKeys3 rows_23 = expected3 decode key W 23 :=
  keysFromList3_sound decode key W 23 rows_23 (by rfl)
theorem rejected_23 : ∀ b c : Fin 50, Norm3 decode key 23 b c → (23,b,c) ∉ W → ¬ Covers (SignedK (decode ∘ tuple3 23 b c)) :=
  checkedShard3 decode key W 23 rows_23 all_23 keys_23
end Erdos934.AbelianSix.ProofData.D6_N1_5_10

/- UNCOMPILED. 1 exact stored missing-shift witnesses. -/
namespace Erdos934.AbelianSix.ProofData.D6_N1_5_10
def rows_24 : List (RejectRow3 50) := [⟨26,27,0,0,6⟩]
private def rows_24_chunk_0 : List (RejectRow3 50) := [⟨26,27,0,0,6⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem all_24_fast_0 : rows_24_chunk_0.all (fastRow3 decode 24) = true := by rfl
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem all_24 : rows_24.all (checkRow3 decode 24) = true := by
  apply fastRows3_sound
  change (rows_24_chunk_0).all (fastRow3 decode 24) = true
  simp only [List.all_append, all_24_fast_0, Bool.true_and, Bool.and_true]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem keys_24 : rowKeys3 rows_24 = expected3 decode key W 24 :=
  keysFromList3_sound decode key W 24 rows_24 (by rfl)
theorem rejected_24 : ∀ b c : Fin 50, Norm3 decode key 24 b c → (24,b,c) ∉ W → ¬ Covers (SignedK (decode ∘ tuple3 24 b c)) :=
  checkedShard3 decode key W 24 rows_24 all_24 keys_24
end Erdos934.AbelianSix.ProofData.D6_N1_5_10

