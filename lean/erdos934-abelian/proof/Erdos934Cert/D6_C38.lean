import FastReject
/- UNCOMPILED certificate source, exact canonical projection. -/
namespace Erdos934.AbelianSix.ProofData.D6_C38
abbrev G := ZMod 38
def decode : Fin 38 → G := cyclicDecode 38
def key : G → ℕ := cyclicKey
theorem decode_key : ∀ a, key (decode a)=a.val := cyclic_left
theorem decode_surj : Function.Surjective decode := cyclic_surj
def W : Finset (Fin 38 × Fin 38 × Fin 38) := ([(1,7,11),(1,8,12),(2,3,14),(2,5,16),(3,5,17),(4,6,9),(4,10,13),(6,10,15),(7,8,18),(9,13,15),(11,12,18),(14,16,17)] : List (Fin 38 × Fin 38 × Fin 38)).toFinset
end Erdos934.AbelianSix.ProofData.D6_C38

/- UNCOMPILED. 134 exact stored missing-shift witnesses. -/
namespace Erdos934.AbelianSix.ProofData.D6_C38
def rows_1 : List (RejectRow3 38) := [⟨2,3,0,0,8⟩,⟨2,4,0,0,10⟩,⟨2,5,0,0,12⟩,⟨2,6,0,0,10⟩,⟨2,7,0,0,11⟩,⟨2,8,0,0,12⟩,⟨2,9,0,0,13⟩,⟨2,10,0,0,6⟩,⟨2,11,0,0,6⟩,⟨2,12,0,0,6⟩,⟨2,13,0,0,6⟩,⟨2,14,0,0,6⟩,⟨2,15,0,0,6⟩,⟨2,16,0,0,8⟩,⟨2,17,0,0,6⟩,⟨2,18,0,0,6⟩,⟨3,4,0,0,10⟩,⟨3,5,0,0,12⟩,⟨3,6,0,0,14⟩,⟨3,7,0,0,12⟩,⟨3,8,0,0,13⟩,⟨3,9,0,0,14⟩,⟨3,10,0,0,15⟩,⟨3,11,0,0,18⟩,⟨3,12,0,0,17⟩,⟨3,13,0,0,8⟩,⟨3,14,0,0,8⟩,⟨3,15,0,0,10⟩,⟨3,16,0,0,8⟩,⟨3,17,0,0,8⟩,⟨3,18,0,0,8⟩,⟨4,5,0,0,12⟩,⟨4,6,0,0,14⟩,⟨4,7,0,0,16⟩,⟨4,8,0,0,14⟩,⟨4,9,0,0,15⟩,⟨4,10,0,0,16⟩,⟨4,11,0,0,18⟩,⟨4,12,0,0,18⟩,⟨4,13,0,0,19⟩,⟨4,14,2,2,7⟩,⟨4,15,1,1,13⟩,⟨4,16,0,0,10⟩,⟨4,17,0,0,10⟩,⟨4,18,0,0,10⟩,⟨5,6,0,0,14⟩,⟨5,7,0,0,16⟩,⟨5,8,0,0,18⟩,⟨5,9,0,0,12⟩,⟨5,10,0,0,13⟩,⟨5,11,0,0,8⟩,⟨5,12,0,0,19⟩,⟨5,13,0,0,16⟩,⟨5,14,0,0,17⟩,⟨5,15,0,0,12⟩,⟨5,16,0,0,8⟩,⟨5,17,0,0,8⟩,⟨5,18,0,0,8⟩,⟨6,7,0,0,10⟩,⟨6,8,0,0,18⟩,⟨6,9,1,1,19⟩,⟨6,10,0,0,14⟩,⟨6,11,0,0,14⟩,⟨6,12,0,0,9⟩,⟨6,13,0,0,9⟩,⟨6,14,1,1,3⟩,⟨6,15,0,0,19⟩,⟨6,16,0,0,19⟩,⟨6,17,0,0,9⟩,⟨6,18,0,0,9⟩,⟨7,8,0,0,4⟩,⟨7,9,0,0,4⟩,⟨7,10,0,1,16⟩,⟨7,12,0,0,16⟩,⟨7,13,0,0,4⟩,⟨7,14,0,0,4⟩,⟨7,15,0,0,4⟩,⟨7,16,0,0,4⟩,⟨7,17,0,0,12⟩,⟨7,18,0,0,4⟩,⟨8,9,0,0,4⟩,⟨8,10,0,0,4⟩,⟨8,11,0,0,5⟩,⟨8,13,0,0,19⟩,⟨8,14,0,0,4⟩,⟨8,15,0,0,4⟩,⟨8,16,0,0,4⟩,⟨8,17,0,0,11⟩,⟨8,18,0,0,4⟩,⟨9,10,0,0,4⟩,⟨9,11,0,0,4⟩,⟨9,12,0,0,5⟩,⟨9,13,0,0,6⟩,⟨9,14,1,1,3⟩,⟨9,15,0,0,4⟩,⟨9,16,0,0,4⟩,⟨9,17,0,0,6⟩,⟨9,18,0,0,4⟩,⟨10,11,0,0,4⟩,⟨10,12,0,0,4⟩,⟨10,13,0,0,5⟩,⟨10,14,0,0,6⟩,⟨10,15,0,1,32⟩,⟨10,16,0,0,4⟩,⟨10,17,0,0,13⟩,⟨10,18,0,0,4⟩,⟨11,12,0,0,4⟩,⟨11,13,0,0,4⟩,⟨11,14,0,0,5⟩,⟨11,15,0,0,6⟩,⟨11,16,0,0,8⟩,⟨11,17,0,0,8⟩,⟨11,18,0,0,4⟩,⟨12,13,0,0,4⟩,⟨12,14,0,0,4⟩,⟨12,15,0,0,5⟩,⟨12,16,0,0,8⟩,⟨12,17,0,0,7⟩,⟨12,18,0,0,4⟩,⟨13,14,0,0,4⟩,⟨13,15,0,0,4⟩,⟨13,16,0,0,19⟩,⟨13,17,0,0,6⟩,⟨13,18,0,0,9⟩,⟨14,15,0,0,4⟩,⟨14,16,0,0,4⟩,⟨14,17,0,1,30⟩,⟨14,18,0,0,8⟩,⟨15,16,0,0,4⟩,⟨15,17,0,0,10⟩,⟨15,18,0,0,10⟩,⟨16,17,0,0,8⟩,⟨16,18,0,0,8⟩,⟨17,18,0,0,6⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem all_1 : rows_1.all (checkRow3 decode 1) = true :=
  fastRows3_sound decode 1 rows_1 (by rfl)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem keys_1 : rowKeys3 rows_1 = expected3 decode key W 1 := by decide
theorem rejected_1 : ∀ b c : Fin 38, Norm3 decode key 1 b c → (1,b,c) ∉ W → ¬ Covers (SignedK (decode ∘ tuple3 1 b c)) :=
  checkedShard3 decode key W 1 rows_1 all_1 keys_1
end Erdos934.AbelianSix.ProofData.D6_C38

/- UNCOMPILED. 118 exact stored missing-shift witnesses. -/
namespace Erdos934.AbelianSix.ProofData.D6_C38
def rows_2 : List (RejectRow3 38) := [⟨3,4,0,0,11⟩,⟨3,5,0,0,11⟩,⟨3,6,0,0,13⟩,⟨3,7,0,0,13⟩,⟨3,8,0,0,15⟩,⟨3,9,0,0,15⟩,⟨3,10,0,0,17⟩,⟨3,11,0,0,17⟩,⟨3,12,0,0,18⟩,⟨3,13,0,0,19⟩,⟨3,15,0,0,9⟩,⟨3,16,0,0,9⟩,⟨3,17,0,0,9⟩,⟨3,18,0,0,9⟩,⟨4,5,0,0,13⟩,⟨4,6,0,0,1⟩,⟨4,7,0,0,15⟩,⟨4,8,0,0,1⟩,⟨4,9,0,0,1⟩,⟨4,10,0,0,1⟩,⟨4,11,0,0,1⟩,⟨4,12,0,0,1⟩,⟨4,13,0,0,1⟩,⟨4,14,0,0,1⟩,⟨4,15,0,0,1⟩,⟨4,16,0,0,1⟩,⟨4,17,0,0,1⟩,⟨4,18,0,0,1⟩,⟨5,6,0,0,15⟩,⟨5,7,0,0,13⟩,⟨5,8,0,0,17⟩,⟨5,9,0,0,15⟩,⟨5,10,0,0,11⟩,⟨5,11,0,0,17⟩,⟨5,12,0,0,11⟩,⟨5,13,0,0,19⟩,⟨5,14,0,0,13⟩,⟨5,15,0,0,14⟩,⟨5,17,0,0,11⟩,⟨5,18,0,0,19⟩,⟨6,7,0,0,17⟩,⟨6,8,0,0,1⟩,⟨6,9,0,0,19⟩,⟨6,10,0,0,1⟩,⟨6,11,0,0,1⟩,⟨6,12,0,0,1⟩,⟨6,13,0,0,1⟩,⟨6,14,0,0,1⟩,⟨6,15,0,0,1⟩,⟨6,16,0,0,1⟩,⟨6,17,0,0,1⟩,⟨6,18,0,0,1⟩,⟨7,8,0,0,19⟩,⟨7,9,0,0,1⟩,⟨7,10,0,0,13⟩,⟨7,11,0,0,1⟩,⟨7,12,0,0,1⟩,⟨7,13,0,0,1⟩,⟨7,14,0,0,1⟩,⟨7,15,0,0,1⟩,⟨7,16,0,0,1⟩,⟨7,17,0,0,1⟩,⟨7,18,0,0,1⟩,⟨8,9,0,1,35⟩,⟨8,10,0,0,1⟩,⟨8,11,1,1,7⟩,⟨8,12,0,0,1⟩,⟨8,13,0,0,1⟩,⟨8,14,0,0,1⟩,⟨8,15,0,0,1⟩,⟨8,16,0,0,1⟩,⟨8,17,0,0,1⟩,⟨8,18,0,0,1⟩,⟨9,10,0,0,15⟩,⟨9,11,0,0,1⟩,⟨9,12,2,2,13⟩,⟨9,13,0,0,1⟩,⟨9,14,0,0,1⟩,⟨9,15,0,0,1⟩,⟨9,16,0,0,1⟩,⟨9,17,0,0,1⟩,⟨9,18,0,0,1⟩,⟨10,11,0,0,5⟩,⟨10,12,0,0,1⟩,⟨10,13,0,0,7⟩,⟨10,14,0,0,1⟩,⟨10,15,0,0,1⟩,⟨10,16,0,0,1⟩,⟨10,17,0,0,1⟩,⟨10,18,0,0,1⟩,⟨11,12,0,0,5⟩,⟨11,13,0,0,1⟩,⟨11,14,0,0,17⟩,⟨11,15,0,0,1⟩,⟨11,16,0,0,1⟩,⟨11,17,0,0,1⟩,⟨11,18,0,0,1⟩,⟨12,13,0,0,5⟩,⟨12,14,0,0,1⟩,⟨12,15,0,0,7⟩,⟨12,16,0,0,1⟩,⟨12,17,0,0,1⟩,⟨12,18,0,0,1⟩,⟨13,14,0,0,5⟩,⟨13,15,0,0,1⟩,⟨13,16,0,0,19⟩,⟨13,17,0,0,1⟩,⟨13,18,0,0,1⟩,⟨14,15,0,0,5⟩,⟨14,16,0,0,1⟩,⟨14,17,0,0,11⟩,⟨14,18,0,0,1⟩,⟨15,16,0,1,28⟩,⟨15,17,0,0,1⟩,⟨15,18,0,0,9⟩,⟨16,17,0,0,9⟩,⟨16,18,0,0,1⟩,⟨17,18,0,0,7⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem all_2 : rows_2.all (checkRow3 decode 2) = true :=
  fastRows3_sound decode 2 rows_2 (by rfl)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem keys_2 : rowKeys3 rows_2 = expected3 decode key W 2 := by decide
theorem rejected_2 : ∀ b c : Fin 38, Norm3 decode key 2 b c → (2,b,c) ∉ W → ¬ Covers (SignedK (decode ∘ tuple3 2 b c)) :=
  checkedShard3 decode key W 2 rows_2 all_2 keys_2
end Erdos934.AbelianSix.ProofData.D6_C38

/- UNCOMPILED. 104 exact stored missing-shift witnesses. -/
namespace Erdos934.AbelianSix.ProofData.D6_C38
def rows_3 : List (RejectRow3 38) := [⟨4,5,0,0,14⟩,⟨4,6,0,0,14⟩,⟨4,7,0,0,12⟩,⟨4,8,0,0,17⟩,⟨4,9,0,0,14⟩,⟨4,10,0,0,12⟩,⟨4,11,1,1,9⟩,⟨4,12,1,1,17⟩,⟨4,13,0,1,14⟩,⟨4,14,0,0,12⟩,⟨4,15,0,0,13⟩,⟨4,16,0,0,14⟩,⟨4,17,0,0,12⟩,⟨4,18,1,1,9⟩,⟨5,6,0,0,16⟩,⟨5,7,0,0,16⟩,⟨5,8,0,0,4⟩,⟨5,9,0,0,16⟩,⟨5,10,0,0,14⟩,⟨5,11,0,0,4⟩,⟨5,12,0,0,16⟩,⟨5,13,0,0,4⟩,⟨5,14,0,0,4⟩,⟨5,15,0,0,4⟩,⟨5,16,0,0,4⟩,⟨5,18,0,0,4⟩,⟨6,7,0,0,5⟩,⟨6,8,0,0,4⟩,⟨6,9,0,0,1⟩,⟨6,10,0,0,2⟩,⟨6,11,0,0,1⟩,⟨6,12,0,0,1⟩,⟨6,13,0,0,1⟩,⟨6,14,0,0,1⟩,⟨6,15,0,0,1⟩,⟨6,16,0,0,1⟩,⟨6,17,0,0,2⟩,⟨6,18,0,0,4⟩,⟨7,8,0,2,12⟩,⟨7,9,0,0,8⟩,⟨7,10,0,0,2⟩,⟨7,11,0,0,2⟩,⟨7,12,1,1,18⟩,⟨7,13,0,0,2⟩,⟨7,14,0,0,2⟩,⟨7,15,0,0,2⟩,⟨7,16,0,0,2⟩,⟨7,17,0,0,2⟩,⟨7,18,0,0,19⟩,⟨8,9,0,0,7⟩,⟨8,10,0,0,12⟩,⟨8,11,0,0,1⟩,⟨8,12,0,0,10⟩,⟨8,13,0,0,1⟩,⟨8,14,0,0,1⟩,⟨8,15,0,0,1⟩,⟨8,16,0,0,1⟩,⟨8,17,0,1,2⟩,⟨8,18,0,0,4⟩,⟨9,10,0,0,5⟩,⟨9,11,0,0,4⟩,⟨9,12,0,0,1⟩,⟨9,13,0,0,2⟩,⟨9,14,0,0,1⟩,⟨9,15,0,0,1⟩,⟨9,16,0,0,1⟩,⟨9,17,0,0,2⟩,⟨9,18,0,0,4⟩,⟨10,11,0,0,12⟩,⟨10,12,0,0,8⟩,⟨10,13,0,0,1⟩,⟨10,14,0,0,2⟩,⟨10,15,0,0,1⟩,⟨10,16,0,0,1⟩,⟨10,17,0,0,2⟩,⟨10,18,0,0,19⟩,⟨11,12,0,0,7⟩,⟨11,13,0,0,4⟩,⟨11,14,0,0,1⟩,⟨11,15,0,0,2⟩,⟨11,16,0,0,1⟩,⟨11,17,0,0,2⟩,⟨11,18,1,1,1⟩,⟨12,13,0,0,5⟩,⟨12,14,0,0,4⟩,⟨12,15,0,0,1⟩,⟨12,16,0,0,2⟩,⟨12,17,0,0,10⟩,⟨12,18,0,0,4⟩,⟨13,14,0,0,5⟩,⟨13,15,0,0,4⟩,⟨13,16,0,0,1⟩,⟨13,17,0,0,2⟩,⟨13,18,0,0,11⟩,⟨14,15,0,0,16⟩,⟨14,16,0,0,4⟩,⟨14,17,0,0,2⟩,⟨14,18,0,0,16⟩,⟨15,16,0,0,14⟩,⟨15,17,0,0,10⟩,⟨15,18,0,0,4⟩,⟨16,17,0,0,12⟩,⟨16,18,0,0,8⟩,⟨17,18,0,0,8⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem all_3 : rows_3.all (checkRow3 decode 3) = true :=
  fastRows3_sound decode 3 rows_3 (by rfl)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem keys_3 : rowKeys3 rows_3 = expected3 decode key W 3 := by decide
theorem rejected_3 : ∀ b c : Fin 38, Norm3 decode key 3 b c → (3,b,c) ∉ W → ¬ Covers (SignedK (decode ∘ tuple3 3 b c)) :=
  checkedShard3 decode key W 3 rows_3 all_3 keys_3
end Erdos934.AbelianSix.ProofData.D6_C38

/- UNCOMPILED. 89 exact stored missing-shift witnesses. -/
namespace Erdos934.AbelianSix.ProofData.D6_C38
def rows_4 : List (RejectRow3 38) := [⟨5,6,0,0,17⟩,⟨5,7,0,0,17⟩,⟨5,8,0,0,2⟩,⟨5,9,0,0,2⟩,⟨5,10,0,0,7⟩,⟨5,11,0,0,17⟩,⟨5,12,0,0,2⟩,⟨5,13,0,0,2⟩,⟨5,14,0,0,2⟩,⟨5,15,0,0,2⟩,⟨5,16,0,0,19⟩,⟨5,17,0,0,2⟩,⟨5,18,0,0,7⟩,⟨6,7,0,0,19⟩,⟨6,8,0,0,1⟩,⟨6,10,0,0,1⟩,⟨6,11,0,1,18⟩,⟨6,12,0,0,1⟩,⟨6,13,0,0,1⟩,⟨6,14,0,0,1⟩,⟨6,15,0,0,1⟩,⟨6,16,0,0,1⟩,⟨6,17,0,0,1⟩,⟨6,18,0,0,1⟩,⟨7,8,0,0,2⟩,⟨7,9,0,0,19⟩,⟨7,10,0,0,5⟩,⟨7,11,0,0,2⟩,⟨7,12,0,0,2⟩,⟨7,13,0,0,19⟩,⟨7,14,0,0,2⟩,⟨7,15,0,0,2⟩,⟨7,16,0,0,17⟩,⟨7,17,0,0,2⟩,⟨7,18,0,0,5⟩,⟨8,9,0,0,2⟩,⟨8,10,0,0,1⟩,⟨8,11,0,0,2⟩,⟨8,12,0,0,1⟩,⟨8,13,0,0,2⟩,⟨8,14,0,0,1⟩,⟨8,15,0,0,1⟩,⟨8,16,0,0,1⟩,⟨8,17,0,0,1⟩,⟨8,18,0,0,1⟩,⟨9,10,0,0,7⟩,⟨9,11,0,0,10⟩,⟨9,12,0,0,2⟩,⟨9,13,0,0,2⟩,⟨9,14,0,0,2⟩,⟨9,15,0,0,3⟩,⟨9,16,0,0,15⟩,⟨9,17,0,0,2⟩,⟨9,18,0,0,3⟩,⟨10,11,0,0,9⟩,⟨10,12,0,0,1⟩,⟨10,14,0,0,1⟩,⟨10,15,0,0,3⟩,⟨10,16,0,0,1⟩,⟨10,17,0,0,1⟩,⟨10,18,0,0,1⟩,⟨11,12,0,0,2⟩,⟨11,13,0,0,1⟩,⟨11,14,0,0,2⟩,⟨11,15,0,0,1⟩,⟨11,16,0,0,13⟩,⟨11,17,0,0,1⟩,⟨11,18,0,0,1⟩,⟨12,13,0,0,2⟩,⟨12,14,0,0,1⟩,⟨12,15,0,0,2⟩,⟨12,16,0,0,1⟩,⟨12,17,0,0,2⟩,⟨12,18,0,0,1⟩,⟨13,14,0,0,2⟩,⟨13,15,0,0,1⟩,⟨13,16,0,0,11⟩,⟨13,17,0,0,1⟩,⟨13,18,0,0,15⟩,⟨14,15,0,0,2⟩,⟨14,16,0,0,1⟩,⟨14,17,0,0,2⟩,⟨14,18,0,0,1⟩,⟨15,16,0,0,9⟩,⟨15,17,0,0,1⟩,⟨15,18,0,0,13⟩,⟨16,17,0,0,7⟩,⟨16,18,0,0,1⟩,⟨17,18,0,0,11⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem all_4 : rows_4.all (checkRow3 decode 4) = true :=
  fastRows3_sound decode 4 rows_4 (by rfl)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem keys_4 : rowKeys3 rows_4 = expected3 decode key W 4 := by decide
theorem rejected_4 : ∀ b c : Fin 38, Norm3 decode key 4 b c → (4,b,c) ∉ W → ¬ Covers (SignedK (decode ∘ tuple3 4 b c)) :=
  checkedShard3 decode key W 4 rows_4 all_4 keys_4
end Erdos934.AbelianSix.ProofData.D6_C38

/- UNCOMPILED. 78 exact stored missing-shift witnesses. -/
namespace Erdos934.AbelianSix.ProofData.D6_C38
def rows_5 : List (RejectRow3 38) := [⟨6,7,1,1,3⟩,⟨6,8,1,1,15⟩,⟨6,9,0,1,7⟩,⟨6,10,0,0,2⟩,⟨6,11,0,0,2⟩,⟨6,12,0,0,3⟩,⟨6,13,0,0,9⟩,⟨6,14,0,0,2⟩,⟨6,15,0,0,2⟩,⟨6,16,0,0,2⟩,⟨6,17,0,0,2⟩,⟨6,18,1,1,3⟩,⟨7,8,1,1,11⟩,⟨7,9,0,0,6⟩,⟨7,10,0,0,1⟩,⟨7,11,0,0,8⟩,⟨7,12,0,0,1⟩,⟨7,13,0,0,4⟩,⟨7,14,0,0,1⟩,⟨7,15,0,0,1⟩,⟨7,16,0,0,8⟩,⟨7,17,0,0,6⟩,⟨7,18,0,0,1⟩,⟨8,9,0,0,7⟩,⟨8,10,0,0,1⟩,⟨8,11,0,0,4⟩,⟨8,12,0,0,6⟩,⟨8,13,0,0,1⟩,⟨8,14,0,0,7⟩,⟨8,15,0,0,1⟩,⟨8,16,0,0,4⟩,⟨8,17,0,0,6⟩,⟨8,18,0,0,1⟩,⟨9,10,0,0,2⟩,⟨9,11,0,0,8⟩,⟨9,12,0,0,6⟩,⟨9,13,0,0,2⟩,⟨9,14,0,0,2⟩,⟨9,15,0,0,2⟩,⟨9,16,0,0,3⟩,⟨9,17,0,0,2⟩,⟨9,18,0,0,12⟩,⟨10,11,0,0,2⟩,⟨10,12,0,0,1⟩,⟨10,13,0,0,1⟩,⟨10,14,0,0,2⟩,⟨10,15,0,0,1⟩,⟨10,16,0,0,2⟩,⟨10,17,0,0,3⟩,⟨10,18,0,0,1⟩,⟨11,12,0,0,3⟩,⟨11,13,0,0,4⟩,⟨11,14,0,0,7⟩,⟨11,15,0,0,2⟩,⟨11,16,0,0,2⟩,⟨11,17,0,0,2⟩,⟨11,18,0,0,19⟩,⟨12,13,0,0,11⟩,⟨12,14,0,0,1⟩,⟨12,15,0,0,1⟩,⟨12,16,0,0,3⟩,⟨12,17,0,0,3⟩,⟨12,18,0,0,4⟩,⟨13,14,0,0,2⟩,⟨13,15,0,0,1⟩,⟨13,16,0,0,19⟩,⟨13,17,0,0,2⟩,⟨13,18,0,0,1⟩,⟨14,15,0,0,2⟩,⟨14,16,0,0,18⟩,⟨14,17,0,0,6⟩,⟨14,18,0,0,12⟩,⟨15,16,0,0,9⟩,⟨15,17,0,0,14⟩,⟨15,18,0,0,1⟩,⟨16,17,0,0,2⟩,⟨16,18,0,0,14⟩,⟨17,18,0,0,14⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem all_5 : rows_5.all (checkRow3 decode 5) = true :=
  fastRows3_sound decode 5 rows_5 (by rfl)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem keys_5 : rowKeys3 rows_5 = expected3 decode key W 5 := by decide
theorem rejected_5 : ∀ b c : Fin 38, Norm3 decode key 5 b c → (5,b,c) ∉ W → ¬ Covers (SignedK (decode ∘ tuple3 5 b c)) :=
  checkedShard3 decode key W 5 rows_5 all_5 keys_5
end Erdos934.AbelianSix.ProofData.D6_C38

/- UNCOMPILED. 65 exact stored missing-shift witnesses. -/
namespace Erdos934.AbelianSix.ProofData.D6_C38
def rows_6 : List (RejectRow3 38) := [⟨7,8,0,0,3⟩,⟨7,9,0,0,11⟩,⟨7,10,0,1,8⟩,⟨7,11,0,0,3⟩,⟨7,12,0,0,2⟩,⟨7,13,0,0,2⟩,⟨7,14,0,0,3⟩,⟨7,15,0,0,4⟩,⟨7,16,0,0,2⟩,⟨7,17,0,0,3⟩,⟨7,18,0,0,3⟩,⟨8,9,0,0,13⟩,⟨8,10,0,0,1⟩,⟨8,11,0,0,7⟩,⟨8,12,0,0,1⟩,⟨8,13,0,0,3⟩,⟨8,14,0,0,1⟩,⟨8,15,0,0,5⟩,⟨8,16,0,0,1⟩,⟨8,17,0,0,1⟩,⟨8,18,0,0,1⟩,⟨9,10,0,0,8⟩,⟨9,11,0,0,7⟩,⟨9,12,0,0,1⟩,⟨9,13,0,0,5⟩,⟨9,14,0,0,7⟩,⟨9,15,0,0,1⟩,⟨9,16,0,0,2⟩,⟨9,17,0,0,1⟩,⟨9,18,0,0,1⟩,⟨10,11,0,0,3⟩,⟨10,12,0,0,1⟩,⟨10,13,0,0,5⟩,⟨10,14,0,0,1⟩,⟨10,16,0,0,1⟩,⟨10,17,0,0,3⟩,⟨10,18,0,0,1⟩,⟨11,12,0,0,2⟩,⟨11,13,0,0,3⟩,⟨11,14,0,1,4⟩,⟨11,15,0,0,7⟩,⟨11,16,0,0,2⟩,⟨11,17,0,0,3⟩,⟨11,18,0,0,19⟩,⟨12,13,0,0,2⟩,⟨12,14,0,0,1⟩,⟨12,15,0,0,1⟩,⟨12,16,0,0,1⟩,⟨12,17,0,0,7⟩,⟨12,18,0,0,1⟩,⟨13,14,0,0,3⟩,⟨13,15,0,0,5⟩,⟨13,16,0,0,2⟩,⟨13,17,0,0,3⟩,⟨13,18,0,0,3⟩,⟨14,15,0,0,13⟩,⟨14,16,0,0,1⟩,⟨14,17,0,0,19⟩,⟨14,18,0,0,1⟩,⟨15,16,0,0,19⟩,⟨15,17,0,0,1⟩,⟨15,18,0,0,7⟩,⟨16,17,0,0,3⟩,⟨16,18,0,0,1⟩,⟨17,18,0,0,13⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem all_6 : rows_6.all (checkRow3 decode 6) = true :=
  fastRows3_sound decode 6 rows_6 (by rfl)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem keys_6 : rowKeys3 rows_6 = expected3 decode key W 6 := by decide
theorem rejected_6 : ∀ b c : Fin 38, Norm3 decode key 6 b c → (6,b,c) ∉ W → ¬ Covers (SignedK (decode ∘ tuple3 6 b c)) :=
  checkedShard3 decode key W 6 rows_6 all_6 keys_6
end Erdos934.AbelianSix.ProofData.D6_C38

/- UNCOMPILED. 54 exact stored missing-shift witnesses. -/
namespace Erdos934.AbelianSix.ProofData.D6_C38
def rows_7 : List (RejectRow3 38) := [⟨8,9,0,0,3⟩,⟨8,10,0,0,12⟩,⟨8,11,0,0,2⟩,⟨8,12,0,0,10⟩,⟨8,13,0,0,3⟩,⟨8,14,0,0,2⟩,⟨8,15,0,0,2⟩,⟨8,16,0,0,3⟩,⟨8,17,0,0,5⟩,⟨9,10,1,1,4⟩,⟨9,11,0,0,1⟩,⟨9,12,0,0,1⟩,⟨9,13,0,0,8⟩,⟨9,14,0,0,1⟩,⟨9,15,0,0,3⟩,⟨9,16,0,0,3⟩,⟨9,17,0,0,6⟩,⟨9,18,0,0,1⟩,⟨10,11,0,0,2⟩,⟨10,12,0,0,1⟩,⟨10,13,0,0,2⟩,⟨10,14,0,0,1⟩,⟨10,15,0,0,19⟩,⟨10,16,2,2,11⟩,⟨10,17,0,0,1⟩,⟨10,18,0,0,12⟩,⟨11,12,0,0,10⟩,⟨11,13,0,0,8⟩,⟨11,14,0,0,1⟩,⟨11,15,0,0,2⟩,⟨11,16,0,0,10⟩,⟨11,17,0,0,2⟩,⟨11,18,0,0,1⟩,⟨12,13,0,0,3⟩,⟨12,14,0,0,1⟩,⟨12,15,0,0,6⟩,⟨12,16,0,0,18⟩,⟨12,17,0,0,1⟩,⟨12,18,0,0,3⟩,⟨13,14,0,0,2⟩,⟨13,15,0,0,4⟩,⟨13,16,1,1,8⟩,⟨13,17,0,0,2⟩,⟨13,18,0,0,3⟩,⟨14,15,0,0,4⟩,⟨14,16,0,0,4⟩,⟨14,17,0,0,1⟩,⟨14,18,0,0,8⟩,⟨15,16,0,0,3⟩,⟨15,17,0,0,12⟩,⟨15,18,0,0,19⟩,⟨16,17,0,0,18⟩,⟨16,18,0,0,10⟩,⟨17,18,0,0,12⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem all_7 : rows_7.all (checkRow3 decode 7) = true :=
  fastRows3_sound decode 7 rows_7 (by rfl)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem keys_7 : rowKeys3 rows_7 = expected3 decode key W 7 := by decide
theorem rejected_7 : ∀ b c : Fin 38, Norm3 decode key 7 b c → (7,b,c) ∉ W → ¬ Covers (SignedK (decode ∘ tuple3 7 b c)) :=
  checkedShard3 decode key W 7 rows_7 all_7 keys_7
end Erdos934.AbelianSix.ProofData.D6_C38

/- UNCOMPILED. 45 exact stored missing-shift witnesses. -/
namespace Erdos934.AbelianSix.ProofData.D6_C38
def rows_8 : List (RejectRow3 38) := [⟨9,10,0,0,3⟩,⟨9,11,0,0,4⟩,⟨9,12,0,0,2⟩,⟨9,13,0,0,2⟩,⟨9,14,0,0,4⟩,⟨9,15,0,0,3⟩,⟨9,16,0,0,3⟩,⟨9,17,0,0,2⟩,⟨9,18,0,0,5⟩,⟨10,11,0,0,4⟩,⟨10,12,0,0,1⟩,⟨10,13,0,0,1⟩,⟨10,14,0,0,1⟩,⟨10,15,0,0,4⟩,⟨10,16,0,0,1⟩,⟨10,17,1,1,5⟩,⟨10,18,0,0,1⟩,⟨11,12,0,0,2⟩,⟨11,13,0,0,1⟩,⟨11,14,0,0,1⟩,⟨11,15,0,0,2⟩,⟨11,16,0,0,1⟩,⟨11,17,0,0,7⟩,⟨11,18,0,0,13⟩,⟨12,13,0,0,2⟩,⟨12,14,0,0,1⟩,⟨12,15,0,0,2⟩,⟨12,16,0,0,1⟩,⟨12,17,0,0,2⟩,⟨12,18,0,0,1⟩,⟨13,14,0,0,15⟩,⟨13,15,0,0,11⟩,⟨13,16,0,0,7⟩,⟨13,17,0,0,2⟩,⟨13,18,0,0,11⟩,⟨14,15,0,0,3⟩,⟨14,16,0,0,1⟩,⟨14,17,0,0,19⟩,⟨14,18,0,0,1⟩,⟨15,16,0,0,3⟩,⟨15,17,0,0,3⟩,⟨15,18,0,0,9⟩,⟨16,17,0,0,10⟩,⟨16,18,0,0,1⟩,⟨17,18,0,0,15⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem all_8 : rows_8.all (checkRow3 decode 8) = true :=
  fastRows3_sound decode 8 rows_8 (by rfl)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem keys_8 : rowKeys3 rows_8 = expected3 decode key W 8 := by decide
theorem rejected_8 : ∀ b c : Fin 38, Norm3 decode key 8 b c → (8,b,c) ∉ W → ¬ Covers (SignedK (decode ∘ tuple3 8 b c)) :=
  checkedShard3 decode key W 8 rows_8 all_8 keys_8
end Erdos934.AbelianSix.ProofData.D6_C38

/- UNCOMPILED. 35 exact stored missing-shift witnesses. -/
namespace Erdos934.AbelianSix.ProofData.D6_C38
def rows_9 : List (RejectRow3 38) := [⟨10,11,0,0,3⟩,⟨10,12,0,0,4⟩,⟨10,13,0,0,2⟩,⟨10,14,0,0,2⟩,⟨10,15,0,0,2⟩,⟨10,16,0,0,5⟩,⟨10,17,0,0,6⟩,⟨10,18,0,0,3⟩,⟨11,12,0,0,4⟩,⟨11,13,0,0,1⟩,⟨11,14,0,0,8⟩,⟨11,15,0,0,10⟩,⟨11,16,0,0,1⟩,⟨11,17,0,0,14⟩,⟨11,18,0,0,1⟩,⟨12,13,0,0,2⟩,⟨12,14,0,0,13⟩,⟨12,15,0,0,4⟩,⟨12,16,1,1,11⟩,⟨12,17,0,0,2⟩,⟨12,18,0,0,4⟩,⟨13,14,0,1,17⟩,⟨13,16,0,0,1⟩,⟨13,17,0,0,2⟩,⟨13,18,0,0,1⟩,⟨14,15,0,0,2⟩,⟨14,16,0,0,12⟩,⟨14,17,0,1,11⟩,⟨14,18,0,0,8⟩,⟨15,16,0,0,12⟩,⟨15,17,0,0,10⟩,⟨15,18,0,0,10⟩,⟨16,17,0,0,19⟩,⟨16,18,0,0,1⟩,⟨17,18,0,0,14⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem all_9 : rows_9.all (checkRow3 decode 9) = true :=
  fastRows3_sound decode 9 rows_9 (by rfl)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem keys_9 : rowKeys3 rows_9 = expected3 decode key W 9 := by decide
theorem rejected_9 : ∀ b c : Fin 38, Norm3 decode key 9 b c → (9,b,c) ∉ W → ¬ Covers (SignedK (decode ∘ tuple3 9 b c)) :=
  checkedShard3 decode key W 9 rows_9 all_9 keys_9
end Erdos934.AbelianSix.ProofData.D6_C38

/- UNCOMPILED. 28 exact stored missing-shift witnesses. -/
namespace Erdos934.AbelianSix.ProofData.D6_C38
def rows_10 : List (RejectRow3 38) := [⟨11,12,0,0,3⟩,⟨11,13,0,0,19⟩,⟨11,14,0,0,2⟩,⟨11,15,0,0,19⟩,⟨11,16,0,0,3⟩,⟨11,17,0,0,2⟩,⟨11,18,0,0,4⟩,⟨12,13,0,0,17⟩,⟨12,14,0,0,1⟩,⟨12,15,0,0,9⟩,⟨12,16,0,0,1⟩,⟨12,17,0,0,13⟩,⟨12,18,0,0,1⟩,⟨13,14,0,0,19⟩,⟨13,15,0,0,1⟩,⟨13,16,0,0,11⟩,⟨13,17,0,0,9⟩,⟨13,18,0,0,1⟩,⟨14,15,0,0,7⟩,⟨14,16,0,0,1⟩,⟨14,17,0,0,2⟩,⟨14,18,0,0,1⟩,⟨15,16,0,0,14⟩,⟨15,17,0,0,9⟩,⟨15,18,0,0,1⟩,⟨16,17,0,0,13⟩,⟨16,18,0,0,1⟩,⟨17,18,0,0,5⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem all_10 : rows_10.all (checkRow3 decode 10) = true :=
  fastRows3_sound decode 10 rows_10 (by rfl)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem keys_10 : rowKeys3 rows_10 = expected3 decode key W 10 := by decide
theorem rejected_10 : ∀ b c : Fin 38, Norm3 decode key 10 b c → (10,b,c) ∉ W → ¬ Covers (SignedK (decode ∘ tuple3 10 b c)) :=
  checkedShard3 decode key W 10 rows_10 all_10 keys_10
end Erdos934.AbelianSix.ProofData.D6_C38

/- UNCOMPILED. 20 exact stored missing-shift witnesses. -/
namespace Erdos934.AbelianSix.ProofData.D6_C38
def rows_11 : List (RejectRow3 38) := [⟨12,13,0,0,6⟩,⟨12,14,0,0,6⟩,⟨12,15,0,0,2⟩,⟨12,16,0,0,2⟩,⟨12,17,0,0,8⟩,⟨13,14,0,0,4⟩,⟨13,15,0,0,6⟩,⟨13,16,0,0,4⟩,⟨13,17,0,0,18⟩,⟨13,18,0,0,8⟩,⟨14,15,0,0,6⟩,⟨14,16,0,0,4⟩,⟨14,17,0,0,9⟩,⟨14,18,0,0,12⟩,⟨15,16,0,0,2⟩,⟨15,17,0,0,14⟩,⟨15,18,0,0,10⟩,⟨16,17,0,0,2⟩,⟨16,18,0,0,1⟩,⟨17,18,0,0,19⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem all_11 : rows_11.all (checkRow3 decode 11) = true :=
  fastRows3_sound decode 11 rows_11 (by rfl)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem keys_11 : rowKeys3 rows_11 = expected3 decode key W 11 := by decide
theorem rejected_11 : ∀ b c : Fin 38, Norm3 decode key 11 b c → (11,b,c) ∉ W → ¬ Covers (SignedK (decode ∘ tuple3 11 b c)) :=
  checkedShard3 decode key W 11 rows_11 all_11 keys_11
end Erdos934.AbelianSix.ProofData.D6_C38

/- UNCOMPILED. 15 exact stored missing-shift witnesses. -/
namespace Erdos934.AbelianSix.ProofData.D6_C38
def rows_12 : List (RejectRow3 38) := [⟨13,14,0,0,3⟩,⟨13,15,0,0,5⟩,⟨13,16,0,0,5⟩,⟨13,17,0,0,6⟩,⟨13,18,0,0,3⟩,⟨14,15,0,0,5⟩,⟨14,16,0,0,1⟩,⟨14,17,0,0,1⟩,⟨14,18,0,0,1⟩,⟨15,16,0,0,17⟩,⟨15,17,0,0,13⟩,⟨15,18,0,0,13⟩,⟨16,17,0,0,15⟩,⟨16,18,0,0,1⟩,⟨17,18,0,0,19⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem all_12 : rows_12.all (checkRow3 decode 12) = true :=
  fastRows3_sound decode 12 rows_12 (by rfl)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem keys_12 : rowKeys3 rows_12 = expected3 decode key W 12 := by decide
theorem rejected_12 : ∀ b c : Fin 38, Norm3 decode key 12 b c → (12,b,c) ∉ W → ¬ Covers (SignedK (decode ∘ tuple3 12 b c)) :=
  checkedShard3 decode key W 12 rows_12 all_12 keys_12
end Erdos934.AbelianSix.ProofData.D6_C38

/- UNCOMPILED. 10 exact stored missing-shift witnesses. -/
namespace Erdos934.AbelianSix.ProofData.D6_C38
def rows_13 : List (RejectRow3 38) := [⟨14,15,0,0,6⟩,⟨14,16,0,0,18⟩,⟨14,17,0,0,19⟩,⟨14,18,0,0,16⟩,⟨15,16,0,1,18⟩,⟨15,17,0,0,14⟩,⟨15,18,0,0,4⟩,⟨16,17,0,0,2⟩,⟨16,18,0,0,14⟩,⟨17,18,0,0,19⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem all_13 : rows_13.all (checkRow3 decode 13) = true :=
  fastRows3_sound decode 13 rows_13 (by rfl)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem keys_13 : rowKeys3 rows_13 = expected3 decode key W 13 := by decide
theorem rejected_13 : ∀ b c : Fin 38, Norm3 decode key 13 b c → (13,b,c) ∉ W → ¬ Covers (SignedK (decode ∘ tuple3 13 b c)) :=
  checkedShard3 decode key W 13 rows_13 all_13 keys_13
end Erdos934.AbelianSix.ProofData.D6_C38

/- UNCOMPILED. 5 exact stored missing-shift witnesses. -/
namespace Erdos934.AbelianSix.ProofData.D6_C38
def rows_14 : List (RejectRow3 38) := [⟨15,16,0,0,3⟩,⟨15,17,0,0,19⟩,⟨15,18,0,0,7⟩,⟨16,18,0,0,1⟩,⟨17,18,0,0,5⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem all_14 : rows_14.all (checkRow3 decode 14) = true :=
  fastRows3_sound decode 14 rows_14 (by rfl)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem keys_14 : rowKeys3 rows_14 = expected3 decode key W 14 := by decide
theorem rejected_14 : ∀ b c : Fin 38, Norm3 decode key 14 b c → (14,b,c) ∉ W → ¬ Covers (SignedK (decode ∘ tuple3 14 b c)) :=
  checkedShard3 decode key W 14 rows_14 all_14 keys_14
end Erdos934.AbelianSix.ProofData.D6_C38

/- UNCOMPILED. 3 exact stored missing-shift witnesses. -/
namespace Erdos934.AbelianSix.ProofData.D6_C38
def rows_15 : List (RejectRow3 38) := [⟨16,17,0,0,3⟩,⟨16,18,2,2,9⟩,⟨17,18,1,1,7⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem all_15 : rows_15.all (checkRow3 decode 15) = true :=
  fastRows3_sound decode 15 rows_15 (by rfl)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem keys_15 : rowKeys3 rows_15 = expected3 decode key W 15 := by decide
theorem rejected_15 : ∀ b c : Fin 38, Norm3 decode key 15 b c → (15,b,c) ∉ W → ¬ Covers (SignedK (decode ∘ tuple3 15 b c)) :=
  checkedShard3 decode key W 15 rows_15 all_15 keys_15
end Erdos934.AbelianSix.ProofData.D6_C38

/- UNCOMPILED. 1 exact stored missing-shift witnesses. -/
namespace Erdos934.AbelianSix.ProofData.D6_C38
def rows_16 : List (RejectRow3 38) := [⟨17,18,0,0,7⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem all_16 : rows_16.all (checkRow3 decode 16) = true :=
  fastRows3_sound decode 16 rows_16 (by rfl)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem keys_16 : rowKeys3 rows_16 = expected3 decode key W 16 := by decide
theorem rejected_16 : ∀ b c : Fin 38, Norm3 decode key 16 b c → (16,b,c) ∉ W → ¬ Covers (SignedK (decode ∘ tuple3 16 b c)) :=
  checkedShard3 decode key W 16 rows_16 all_16 keys_16
end Erdos934.AbelianSix.ProofData.D6_C38

/- UNCOMPILED group aggregate. Covers ALL leading codes including empty shards. -/
namespace Erdos934.AbelianSix.ProofData.D6_C38
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem rejected_all (a : Fin 38) : ∀ b c : Fin 38, Norm3 decode key a b c → (a,b,c) ∉ W → ¬ Covers (SignedK (decode ∘ tuple3 a b c)) := by
  fin_cases a
  · exact checkedShard3 decode key W 0 [] (by rfl) (by decide)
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
  · exact rejected_11
  · exact rejected_12
  · exact rejected_13
  · exact rejected_14
  · exact rejected_15
  · exact rejected_16
  · exact checkedShard3 decode key W 17 [] (by rfl) (by decide)
  · exact checkedShard3 decode key W 18 [] (by rfl) (by decide)
  · exact checkedShard3 decode key W 19 [] (by rfl) (by decide)
  · exact checkedShard3 decode key W 20 [] (by rfl) (by decide)
  · exact checkedShard3 decode key W 21 [] (by rfl) (by decide)
  · exact checkedShard3 decode key W 22 [] (by rfl) (by decide)
  · exact checkedShard3 decode key W 23 [] (by rfl) (by decide)
  · exact checkedShard3 decode key W 24 [] (by rfl) (by decide)
  · exact checkedShard3 decode key W 25 [] (by rfl) (by decide)
  · exact checkedShard3 decode key W 26 [] (by rfl) (by decide)
  · exact checkedShard3 decode key W 27 [] (by rfl) (by decide)
  · exact checkedShard3 decode key W 28 [] (by rfl) (by decide)
  · exact checkedShard3 decode key W 29 [] (by rfl) (by decide)
  · exact checkedShard3 decode key W 30 [] (by rfl) (by decide)
  · exact checkedShard3 decode key W 31 [] (by rfl) (by decide)
  · exact checkedShard3 decode key W 32 [] (by rfl) (by decide)
  · exact checkedShard3 decode key W 33 [] (by rfl) (by decide)
  · exact checkedShard3 decode key W 34 [] (by rfl) (by decide)
  · exact checkedShard3 decode key W 35 [] (by rfl) (by decide)
  · exact checkedShard3 decode key W 36 [] (by rfl) (by decide)
  · exact checkedShard3 decode key W 37 [] (by rfl) (by decide)
theorem normalize_cover (g : Fin 3 → G) (hg : DistinctPairs g)
    (hc : Covers (SignedK g)) : ∃ a b c, (a,b,c) ∈ W ∧ Norm3 decode key a b c ∧ SignedK (decode ∘ tuple3 a b c) = SignedK g := by
  obtain ⟨a,b,c,hn,hs⟩ := normalize3 decode key g hg decode_key decode_surj
  refine ⟨a,b,c,?_,hn,hs⟩
  by_contra h
  exact rejected_all a b c hn h (by rw [hs]; exact hc)


theorem winner_codes (a b c : Fin 38) (h : (a,b,c) ∈ W) :
    (a.val,b.val,c.val) ∈ winning38 := by
  simp only [W,List.mem_toFinset,List.mem_cons,List.mem_nil_iff,or_false,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  all_goals decide


end Erdos934.AbelianSix.ProofData.D6_C38
