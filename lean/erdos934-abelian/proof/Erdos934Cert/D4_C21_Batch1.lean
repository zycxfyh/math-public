import Erdos934Cert.D4_C21_Base

/- UNCOMPILED. 6 exact stored missing-shift witnesses. -/
namespace Erdos934.AbelianSix.ProofData.D4_C21
def rows_2 : List (RejectRow2 21) := [⟨3,0,0,9⟩,⟨4,0,0,1⟩,⟨6,0,0,1⟩,⟨7,0,0,1⟩,⟨8,0,0,1⟩,⟨10,0,0,5⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem all_2 : rows_2.all (checkRow2 decode 2) = true := by rfl
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem keys_2 : rowKeys2 rows_2 = expected2 decode key W 2 := by decide
theorem rejected_2 : ∀ b : Fin 21, Norm2 decode key 2 b → (2,b) ∉ W → ¬ Covers (SignedK (decode ∘ tuple2 2 b)) :=
  checkedShard2 decode key W 2 rows_2 all_2 keys_2
end Erdos934.AbelianSix.ProofData.D4_C21

/- UNCOMPILED. 5 exact stored missing-shift witnesses. -/
namespace Erdos934.AbelianSix.ProofData.D4_C21
def rows_3 : List (RejectRow2 21) := [⟨5,0,0,4⟩,⟨6,0,0,1⟩,⟨7,0,0,2⟩,⟨8,0,0,1⟩,⟨9,0,0,1⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem all_3 : rows_3.all (checkRow2 decode 3) = true := by rfl
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem keys_3 : rowKeys2 rows_3 = expected2 decode key W 3 := by decide
theorem rejected_3 : ∀ b : Fin 21, Norm2 decode key 3 b → (3,b) ∉ W → ¬ Covers (SignedK (decode ∘ tuple2 3 b)) :=
  checkedShard2 decode key W 3 rows_3 all_3 keys_3
end Erdos934.AbelianSix.ProofData.D4_C21

/- UNCOMPILED. 5 exact stored missing-shift witnesses. -/
namespace Erdos934.AbelianSix.ProofData.D4_C21
def rows_4 : List (RejectRow2 21) := [⟨5,0,0,2⟩,⟨6,0,0,1⟩,⟨7,0,0,2⟩,⟨8,0,0,2⟩,⟨9,0,0,2⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem all_4 : rows_4.all (checkRow2 decode 4) = true := by rfl
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem keys_4 : rowKeys2 rows_4 = expected2 decode key W 4 := by decide
theorem rejected_4 : ∀ b : Fin 21, Norm2 decode key 4 b → (4,b) ∉ W → ¬ Covers (SignedK (decode ∘ tuple2 4 b)) :=
  checkedShard2 decode key W 4 rows_4 all_4 keys_4
end Erdos934.AbelianSix.ProofData.D4_C21

/- UNCOMPILED. 4 exact stored missing-shift witnesses. -/
namespace Erdos934.AbelianSix.ProofData.D4_C21
def rows_5 : List (RejectRow2 21) := [⟨6,0,0,2⟩,⟨7,0,0,1⟩,⟨8,0,0,1⟩,⟨10,0,0,2⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem all_5 : rows_5.all (checkRow2 decode 5) = true := by rfl
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem keys_5 : rowKeys2 rows_5 = expected2 decode key W 5 := by decide
theorem rejected_5 : ∀ b : Fin 21, Norm2 decode key 5 b → (5,b) ∉ W → ¬ Covers (SignedK (decode ∘ tuple2 5 b)) :=
  checkedShard2 decode key W 5 rows_5 all_5 keys_5
end Erdos934.AbelianSix.ProofData.D4_C21

/- UNCOMPILED. 3 exact stored missing-shift witnesses. -/
namespace Erdos934.AbelianSix.ProofData.D4_C21
def rows_6 : List (RejectRow2 21) := [⟨7,0,0,4⟩,⟨9,0,0,1⟩,⟨10,0,0,8⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem all_6 : rows_6.all (checkRow2 decode 6) = true := by rfl
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem keys_6 : rowKeys2 rows_6 = expected2 decode key W 6 := by decide
theorem rejected_6 : ∀ b : Fin 21, Norm2 decode key 6 b → (6,b) ∉ W → ¬ Covers (SignedK (decode ∘ tuple2 6 b)) :=
  checkedShard2 decode key W 6 rows_6 all_6 keys_6
end Erdos934.AbelianSix.ProofData.D4_C21

/- UNCOMPILED. 3 exact stored missing-shift witnesses. -/
namespace Erdos934.AbelianSix.ProofData.D4_C21
def rows_7 : List (RejectRow2 21) := [⟨8,0,0,3⟩,⟨9,0,0,1⟩,⟨10,0,0,2⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem all_7 : rows_7.all (checkRow2 decode 7) = true := by rfl
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem keys_7 : rowKeys2 rows_7 = expected2 decode key W 7 := by decide
theorem rejected_7 : ∀ b : Fin 21, Norm2 decode key 7 b → (7,b) ∉ W → ¬ Covers (SignedK (decode ∘ tuple2 7 b)) :=
  checkedShard2 decode key W 7 rows_7 all_7 keys_7
end Erdos934.AbelianSix.ProofData.D4_C21

/- UNCOMPILED. 2 exact stored missing-shift witnesses. -/
namespace Erdos934.AbelianSix.ProofData.D4_C21
def rows_8 : List (RejectRow2 21) := [⟨9,0,0,2⟩,⟨10,0,0,4⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem all_8 : rows_8.all (checkRow2 decode 8) = true := by rfl
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem keys_8 : rowKeys2 rows_8 = expected2 decode key W 8 := by decide
theorem rejected_8 : ∀ b : Fin 21, Norm2 decode key 8 b → (8,b) ∉ W → ¬ Covers (SignedK (decode ∘ tuple2 8 b)) :=
  checkedShard2 decode key W 8 rows_8 all_8 keys_8
end Erdos934.AbelianSix.ProofData.D4_C21

/- UNCOMPILED. 1 exact stored missing-shift witnesses. -/
namespace Erdos934.AbelianSix.ProofData.D4_C21
def rows_9 : List (RejectRow2 21) := [⟨10,0,0,4⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem all_9 : rows_9.all (checkRow2 decode 9) = true := by rfl
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem keys_9 : rowKeys2 rows_9 = expected2 decode key W 9 := by decide
theorem rejected_9 : ∀ b : Fin 21, Norm2 decode key 9 b → (9,b) ∉ W → ¬ Covers (SignedK (decode ∘ tuple2 9 b)) :=
  checkedShard2 decode key W 9 rows_9 all_9 keys_9
end Erdos934.AbelianSix.ProofData.D4_C21
