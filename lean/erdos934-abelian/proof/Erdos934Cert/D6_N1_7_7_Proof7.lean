import KeyList
import Erdos934Cert.D6_N1_7_7_Base
/- UNCOMPILED. 21 exact stored missing-shift witnesses. -/
namespace Erdos934.AbelianSix.ProofData.D6_N1_7_7
def rows_20 : List (RejectRow3 49) := [⟨21,22,0,0,3⟩,⟨21,23,0,0,1⟩,⟨21,24,0,0,14⟩,⟨21,25,0,0,1⟩,⟨21,26,0,0,1⟩,⟨21,27,0,0,17⟩,⟨22,23,0,0,2⟩,⟨22,24,0,0,3⟩,⟨22,25,0,0,15⟩,⟨22,26,0,0,2⟩,⟨22,27,0,0,17⟩,⟨23,24,0,0,2⟩,⟨23,25,0,0,1⟩,⟨23,26,0,0,1⟩,⟨23,27,0,0,1⟩,⟨24,25,0,0,3⟩,⟨24,26,0,0,14⟩,⟨24,27,0,0,2⟩,⟨25,26,0,0,15⟩,⟨25,27,0,0,1⟩,⟨26,27,0,0,2⟩]
private def rows_20_chunk_0 : List (RejectRow3 49) := [⟨21,22,0,0,3⟩,⟨21,23,0,0,1⟩,⟨21,24,0,0,14⟩,⟨21,25,0,0,1⟩,⟨21,26,0,0,1⟩,⟨21,27,0,0,17⟩,⟨22,23,0,0,2⟩,⟨22,24,0,0,3⟩,⟨22,25,0,0,15⟩,⟨22,26,0,0,2⟩,⟨22,27,0,0,17⟩,⟨23,24,0,0,2⟩,⟨23,25,0,0,1⟩,⟨23,26,0,0,1⟩,⟨23,27,0,0,1⟩,⟨24,25,0,0,3⟩,⟨24,26,0,0,14⟩,⟨24,27,0,0,2⟩,⟨25,26,0,0,15⟩,⟨25,27,0,0,1⟩,⟨26,27,0,0,2⟩]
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
theorem rejected_20 : ∀ b c : Fin 49, Norm3 decode key 20 b c → (20,b,c) ∉ W → ¬ Covers (SignedK (decode ∘ tuple3 20 b c)) :=
  checkedShard3 decode key W 20 rows_20 all_20 keys_20
end Erdos934.AbelianSix.ProofData.D6_N1_7_7

/- UNCOMPILED. 15 exact stored missing-shift witnesses. -/
namespace Erdos934.AbelianSix.ProofData.D6_N1_7_7
def rows_21 : List (RejectRow3 49) := [⟨22,23,0,0,3⟩,⟨22,24,0,0,9⟩,⟨22,25,0,0,2⟩,⟨22,26,0,0,10⟩,⟨22,27,0,0,3⟩,⟨23,24,0,0,13⟩,⟨23,25,0,0,1⟩,⟨23,26,0,0,1⟩,⟨23,27,0,0,11⟩,⟨24,25,0,0,2⟩,⟨24,26,0,0,1⟩,⟨24,27,0,0,2⟩,⟨25,26,0,0,8⟩,⟨25,27,0,0,12⟩,⟨26,27,0,0,3⟩]
private def rows_21_chunk_0 : List (RejectRow3 49) := [⟨22,23,0,0,3⟩,⟨22,24,0,0,9⟩,⟨22,25,0,0,2⟩,⟨22,26,0,0,10⟩,⟨22,27,0,0,3⟩,⟨23,24,0,0,13⟩,⟨23,25,0,0,1⟩,⟨23,26,0,0,1⟩,⟨23,27,0,0,11⟩,⟨24,25,0,0,2⟩,⟨24,26,0,0,1⟩,⟨24,27,0,0,2⟩,⟨25,26,0,0,8⟩,⟨25,27,0,0,12⟩,⟨26,27,0,0,3⟩]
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
theorem rejected_21 : ∀ b c : Fin 49, Norm3 decode key 21 b c → (21,b,c) ∉ W → ¬ Covers (SignedK (decode ∘ tuple3 21 b c)) :=
  checkedShard3 decode key W 21 rows_21 all_21 keys_21
end Erdos934.AbelianSix.ProofData.D6_N1_7_7

/- UNCOMPILED. 10 exact stored missing-shift witnesses. -/
namespace Erdos934.AbelianSix.ProofData.D6_N1_7_7
def rows_22 : List (RejectRow3 49) := [⟨23,24,0,0,3⟩,⟨23,25,0,0,7⟩,⟨23,26,0,0,2⟩,⟨23,27,0,0,8⟩,⟨24,25,0,0,11⟩,⟨24,26,0,0,1⟩,⟨24,27,0,0,1⟩,⟨25,26,0,0,2⟩,⟨25,27,0,0,1⟩,⟨26,27,0,0,13⟩]
private def rows_22_chunk_0 : List (RejectRow3 49) := [⟨23,24,0,0,3⟩,⟨23,25,0,0,7⟩,⟨23,26,0,0,2⟩,⟨23,27,0,0,8⟩,⟨24,25,0,0,11⟩,⟨24,26,0,0,1⟩,⟨24,27,0,0,1⟩,⟨25,26,0,0,2⟩,⟨25,27,0,0,1⟩,⟨26,27,0,0,13⟩]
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
theorem rejected_22 : ∀ b c : Fin 49, Norm3 decode key 22 b c → (22,b,c) ∉ W → ¬ Covers (SignedK (decode ∘ tuple3 22 b c)) :=
  checkedShard3 decode key W 22 rows_22 all_22 keys_22
end Erdos934.AbelianSix.ProofData.D6_N1_7_7

/- UNCOMPILED. 6 exact stored missing-shift witnesses. -/
namespace Erdos934.AbelianSix.ProofData.D6_N1_7_7
def rows_23 : List (RejectRow3 49) := [⟨24,25,0,0,3⟩,⟨24,26,0,0,12⟩,⟨24,27,0,0,2⟩,⟨25,26,0,0,9⟩,⟨25,27,0,0,1⟩,⟨26,27,0,0,2⟩]
private def rows_23_chunk_0 : List (RejectRow3 49) := [⟨24,25,0,0,3⟩,⟨24,26,0,0,12⟩,⟨24,27,0,0,2⟩,⟨25,26,0,0,9⟩,⟨25,27,0,0,1⟩,⟨26,27,0,0,2⟩]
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
theorem rejected_23 : ∀ b c : Fin 49, Norm3 decode key 23 b c → (23,b,c) ∉ W → ¬ Covers (SignedK (decode ∘ tuple3 23 b c)) :=
  checkedShard3 decode key W 23 rows_23 all_23 keys_23
end Erdos934.AbelianSix.ProofData.D6_N1_7_7

/- UNCOMPILED. 3 exact stored missing-shift witnesses. -/
namespace Erdos934.AbelianSix.ProofData.D6_N1_7_7
def rows_24 : List (RejectRow3 49) := [⟨25,26,0,0,3⟩,⟨25,27,0,0,10⟩,⟨26,27,0,0,7⟩]
private def rows_24_chunk_0 : List (RejectRow3 49) := [⟨25,26,0,0,3⟩,⟨25,27,0,0,10⟩,⟨26,27,0,0,7⟩]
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
theorem rejected_24 : ∀ b c : Fin 49, Norm3 decode key 24 b c → (24,b,c) ∉ W → ¬ Covers (SignedK (decode ∘ tuple3 24 b c)) :=
  checkedShard3 decode key W 24 rows_24 all_24 keys_24
end Erdos934.AbelianSix.ProofData.D6_N1_7_7

/- UNCOMPILED. 1 exact stored missing-shift witnesses. -/
namespace Erdos934.AbelianSix.ProofData.D6_N1_7_7
def rows_25 : List (RejectRow3 49) := [⟨26,27,0,0,3⟩]
private def rows_25_chunk_0 : List (RejectRow3 49) := [⟨26,27,0,0,3⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem all_25_fast_0 : rows_25_chunk_0.all (fastRow3 decode 25) = true := by rfl
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem all_25 : rows_25.all (checkRow3 decode 25) = true := by
  apply fastRows3_sound
  change (rows_25_chunk_0).all (fastRow3 decode 25) = true
  simp only [List.all_append, all_25_fast_0, Bool.true_and, Bool.and_true]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem keys_25 : rowKeys3 rows_25 = expected3 decode key W 25 :=
  keysFromList3_sound decode key W 25 rows_25 (by rfl)
theorem rejected_25 : ∀ b c : Fin 49, Norm3 decode key 25 b c → (25,b,c) ∉ W → ¬ Covers (SignedK (decode ∘ tuple3 25 b c)) :=
  checkedShard3 decode key W 25 rows_25 all_25 keys_25
end Erdos934.AbelianSix.ProofData.D6_N1_7_7

