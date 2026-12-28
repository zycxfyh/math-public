import AbelianSixRejectCertificateCandidate
/- UNCOMPILED certificate source, exact canonical projection. -/
namespace Erdos934.AbelianSix.ProofData.D4_C23
abbrev G := ZMod 23
def decode : Fin 23 → G := cyclicDecode 23
def key : G → ℕ := cyclicKey
theorem decode_key : ∀ a, key (decode a)=a.val := cyclic_left
theorem decode_surj : Function.Surjective decode := cyclic_surj
def W : Finset (Fin 23 × Fin 23) := ([] : List (Fin 23 × Fin 23)).toFinset
end Erdos934.AbelianSix.ProofData.D4_C23

/- UNCOMPILED. 10 exact stored missing-shift witnesses. -/
namespace Erdos934.AbelianSix.ProofData.D4_C23
def rows_1 : List (RejectRow2 23) := [⟨2,0,0,6⟩,⟨3,0,0,8⟩,⟨4,0,0,10⟩,⟨5,0,0,8⟩,⟨6,0,0,9⟩,⟨7,0,0,4⟩,⟨8,0,0,4⟩,⟨9,1,1,3⟩,⟨10,0,0,5⟩,⟨11,0,0,4⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem all_1 : rows_1.all (checkRow2 decode 1) = true := by rfl
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem keys_1 : rowKeys2 rows_1 = expected2 decode key W 1 := by decide
theorem rejected_1 : ∀ b : Fin 23, Norm2 decode key 1 b → (1,b) ∉ W → ¬ Covers (SignedK (decode ∘ tuple2 1 b)) :=
  checkedShard2 decode key W 1 rows_1 all_1 keys_1
end Erdos934.AbelianSix.ProofData.D4_C23

/- UNCOMPILED. 9 exact stored missing-shift witnesses. -/
namespace Erdos934.AbelianSix.ProofData.D4_C23
def rows_2 : List (RejectRow2 23) := [⟨3,0,0,9⟩,⟨4,0,0,1⟩,⟨5,1,1,6⟩,⟨6,0,0,1⟩,⟨7,0,0,1⟩,⟨8,0,0,1⟩,⟨9,0,0,1⟩,⟨10,0,0,7⟩,⟨11,0,0,5⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem all_2 : rows_2.all (checkRow2 decode 2) = true := by rfl
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem keys_2 : rowKeys2 rows_2 = expected2 decode key W 2 := by decide
theorem rejected_2 : ∀ b : Fin 23, Norm2 decode key 2 b → (2,b) ∉ W → ¬ Covers (SignedK (decode ∘ tuple2 2 b)) :=
  checkedShard2 decode key W 2 rows_2 all_2 keys_2
end Erdos934.AbelianSix.ProofData.D4_C23

/- UNCOMPILED. 8 exact stored missing-shift witnesses. -/
namespace Erdos934.AbelianSix.ProofData.D4_C23
def rows_3 : List (RejectRow2 23) := [⟨4,1,1,9⟩,⟨5,0,0,4⟩,⟨6,0,0,1⟩,⟨7,0,0,2⟩,⟨8,0,0,1⟩,⟨9,0,0,1⟩,⟨10,0,0,1⟩,⟨11,0,0,7⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem all_3 : rows_3.all (checkRow2 decode 3) = true := by rfl
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem keys_3 : rowKeys2 rows_3 = expected2 decode key W 3 := by decide
theorem rejected_3 : ∀ b : Fin 23, Norm2 decode key 3 b → (3,b) ∉ W → ¬ Covers (SignedK (decode ∘ tuple2 3 b)) :=
  checkedShard2 decode key W 3 rows_3 all_3 keys_3
end Erdos934.AbelianSix.ProofData.D4_C23

/- UNCOMPILED. 7 exact stored missing-shift witnesses. -/
namespace Erdos934.AbelianSix.ProofData.D4_C23
def rows_4 : List (RejectRow2 23) := [⟨5,0,0,2⟩,⟨6,0,0,1⟩,⟨7,0,0,2⟩,⟨8,0,0,1⟩,⟨9,0,0,2⟩,⟨10,1,1,11⟩,⟨11,0,0,2⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem all_4 : rows_4.all (checkRow2 decode 4) = true := by rfl
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem keys_4 : rowKeys2 rows_4 = expected2 decode key W 4 := by decide
theorem rejected_4 : ∀ b : Fin 23, Norm2 decode key 4 b → (4,b) ∉ W → ¬ Covers (SignedK (decode ∘ tuple2 4 b)) :=
  checkedShard2 decode key W 4 rows_4 all_4 keys_4
end Erdos934.AbelianSix.ProofData.D4_C23

/- UNCOMPILED. 6 exact stored missing-shift witnesses. -/
namespace Erdos934.AbelianSix.ProofData.D4_C23
def rows_5 : List (RejectRow2 23) := [⟨6,0,0,2⟩,⟨7,0,0,1⟩,⟨8,0,0,1⟩,⟨9,0,0,2⟩,⟨10,0,0,1⟩,⟨11,0,0,3⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem all_5 : rows_5.all (checkRow2 decode 5) = true := by rfl
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem keys_5 : rowKeys2 rows_5 = expected2 decode key W 5 := by decide
theorem rejected_5 : ∀ b : Fin 23, Norm2 decode key 5 b → (5,b) ∉ W → ¬ Covers (SignedK (decode ∘ tuple2 5 b)) :=
  checkedShard2 decode key W 5 rows_5 all_5 keys_5
end Erdos934.AbelianSix.ProofData.D4_C23

/- UNCOMPILED. 5 exact stored missing-shift witnesses. -/
namespace Erdos934.AbelianSix.ProofData.D4_C23
def rows_6 : List (RejectRow2 23) := [⟨7,0,0,2⟩,⟨8,1,1,5⟩,⟨9,0,0,4⟩,⟨10,0,0,8⟩,⟨11,0,0,2⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem all_6 : rows_6.all (checkRow2 decode 6) = true := by rfl
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem keys_6 : rowKeys2 rows_6 = expected2 decode key W 6 := by decide
theorem rejected_6 : ∀ b : Fin 23, Norm2 decode key 6 b → (6,b) ∉ W → ¬ Covers (SignedK (decode ∘ tuple2 6 b)) :=
  checkedShard2 decode key W 6 rows_6 all_6 keys_6
end Erdos934.AbelianSix.ProofData.D4_C23

/- UNCOMPILED. 4 exact stored missing-shift witnesses. -/
namespace Erdos934.AbelianSix.ProofData.D4_C23
def rows_7 : List (RejectRow2 23) := [⟨8,0,0,3⟩,⟨9,0,0,1⟩,⟨10,0,0,5⟩,⟨11,0,0,10⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem all_7 : rows_7.all (checkRow2 decode 7) = true := by rfl
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem keys_7 : rowKeys2 rows_7 = expected2 decode key W 7 := by decide
theorem rejected_7 : ∀ b : Fin 23, Norm2 decode key 7 b → (7,b) ∉ W → ¬ Covers (SignedK (decode ∘ tuple2 7 b)) :=
  checkedShard2 decode key W 7 rows_7 all_7 keys_7
end Erdos934.AbelianSix.ProofData.D4_C23

/- UNCOMPILED. 3 exact stored missing-shift witnesses. -/
namespace Erdos934.AbelianSix.ProofData.D4_C23
def rows_8 : List (RejectRow2 23) := [⟨9,0,0,4⟩,⟨10,0,0,4⟩,⟨11,0,0,2⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem all_8 : rows_8.all (checkRow2 decode 8) = true := by rfl
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem keys_8 : rowKeys2 rows_8 = expected2 decode key W 8 := by decide
theorem rejected_8 : ∀ b : Fin 23, Norm2 decode key 8 b → (8,b) ∉ W → ¬ Covers (SignedK (decode ∘ tuple2 8 b)) :=
  checkedShard2 decode key W 8 rows_8 all_8 keys_8
end Erdos934.AbelianSix.ProofData.D4_C23

/- UNCOMPILED. 2 exact stored missing-shift witnesses. -/
namespace Erdos934.AbelianSix.ProofData.D4_C23
def rows_9 : List (RejectRow2 23) := [⟨10,0,0,2⟩,⟨11,1,1,4⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem all_9 : rows_9.all (checkRow2 decode 9) = true := by rfl
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem keys_9 : rowKeys2 rows_9 = expected2 decode key W 9 := by decide
theorem rejected_9 : ∀ b : Fin 23, Norm2 decode key 9 b → (9,b) ∉ W → ¬ Covers (SignedK (decode ∘ tuple2 9 b)) :=
  checkedShard2 decode key W 9 rows_9 all_9 keys_9
end Erdos934.AbelianSix.ProofData.D4_C23

/- UNCOMPILED. 1 exact stored missing-shift witnesses. -/
namespace Erdos934.AbelianSix.ProofData.D4_C23
def rows_10 : List (RejectRow2 23) := [⟨11,0,0,4⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem all_10 : rows_10.all (checkRow2 decode 10) = true := by rfl
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem keys_10 : rowKeys2 rows_10 = expected2 decode key W 10 := by decide
theorem rejected_10 : ∀ b : Fin 23, Norm2 decode key 10 b → (10,b) ∉ W → ¬ Covers (SignedK (decode ∘ tuple2 10 b)) :=
  checkedShard2 decode key W 10 rows_10 all_10 keys_10
end Erdos934.AbelianSix.ProofData.D4_C23

/- UNCOMPILED group aggregate. Covers ALL leading codes including empty shards. -/
namespace Erdos934.AbelianSix.ProofData.D4_C23
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem rejected_all (a : Fin 23) : ∀ b : Fin 23, Norm2 decode key a b → (a,b) ∉ W → ¬ Covers (SignedK (decode ∘ tuple2 a b)) := by
  fin_cases a
  · exact checkedShard2 decode key W 0 [] (by rfl) (by decide)
  · exact rejected_1
  · exact rejected_2
  · exact rejected_3
  · exact rejected_4
  · exact rejected_5
  · exact rejected_6
  · exact rejected_7
  · exact rejected_8
  · exact rejected_9
  · exact rejected_10
  · exact checkedShard2 decode key W 11 [] (by rfl) (by decide)
  · exact checkedShard2 decode key W 12 [] (by rfl) (by decide)
  · exact checkedShard2 decode key W 13 [] (by rfl) (by decide)
  · exact checkedShard2 decode key W 14 [] (by rfl) (by decide)
  · exact checkedShard2 decode key W 15 [] (by rfl) (by decide)
  · exact checkedShard2 decode key W 16 [] (by rfl) (by decide)
  · exact checkedShard2 decode key W 17 [] (by rfl) (by decide)
  · exact checkedShard2 decode key W 18 [] (by rfl) (by decide)
  · exact checkedShard2 decode key W 19 [] (by rfl) (by decide)
  · exact checkedShard2 decode key W 20 [] (by rfl) (by decide)
  · exact checkedShard2 decode key W 21 [] (by rfl) (by decide)
  · exact checkedShard2 decode key W 22 [] (by rfl) (by decide)
theorem normalize_cover (g : Fin 2 → G) (hg : DistinctPairs g)
    (hc : Covers (SignedK g)) : ∃ a b, (a,b) ∈ W ∧ Norm2 decode key a b ∧ SignedK (decode ∘ tuple2 a b) = SignedK g := by
  obtain ⟨a,b,hn,hs⟩ := normalize2 decode key g hg decode_key decode_surj
  refine ⟨a,b,?_,hn,hs⟩
  by_contra h
  exact rejected_all a b hn h (by rw [hs]; exact hc)

theorem no_cover (g : Fin 2 → G) (hg : DistinctPairs g) (hc : Covers (SignedK g)) : False := by
  obtain ⟨a,b,hm,_,_⟩ := normalize_cover g hg hc
  simpa [W] using hm



end Erdos934.AbelianSix.ProofData.D4_C23
