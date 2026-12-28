import Erdos934Cert.D6_C51_Base
import Erdos934Cert.D6_C51_Proof1
import Erdos934Cert.D6_C51_Proof2
import Erdos934Cert.D6_C51_Proof3
import Erdos934Cert.D6_C51_Proof4
import Erdos934Cert.D6_C51_Proof5
import Erdos934Cert.D6_C51_Proof6
import Erdos934Cert.D6_C51_Proof7
import Erdos934Cert.D6_C51_Proof8
/- UNCOMPILED group aggregate. Covers ALL leading codes including empty shards. -/
namespace Erdos934.AbelianSix.ProofData.D6_C51
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem rejected_all (a : Fin 51) : ∀ b c : Fin 51, Norm3 decode key a b c → (a,b,c) ∉ W → ¬ Covers (SignedK (decode ∘ tuple3 a b c)) := by
  fin_cases a
  · exact checkedShard3 decode key W 0 [] (by rfl) (keysFromList3_sound decode key W 0 [] (by rfl))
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
  · exact rejected_17
  · exact rejected_18
  · exact rejected_19
  · exact rejected_20
  · exact rejected_21
  · exact rejected_22
  · exact rejected_23
  · exact checkedShard3 decode key W 24 [] (by rfl) (keysFromList3_sound decode key W 24 [] (by rfl))
  · exact checkedShard3 decode key W 25 [] (by rfl) (keysFromList3_sound decode key W 25 [] (by rfl))
  · exact checkedShard3 decode key W 26 [] (by rfl) (keysFromList3_sound decode key W 26 [] (by rfl))
  · exact checkedShard3 decode key W 27 [] (by rfl) (keysFromList3_sound decode key W 27 [] (by rfl))
  · exact checkedShard3 decode key W 28 [] (by rfl) (keysFromList3_sound decode key W 28 [] (by rfl))
  · exact checkedShard3 decode key W 29 [] (by rfl) (keysFromList3_sound decode key W 29 [] (by rfl))
  · exact checkedShard3 decode key W 30 [] (by rfl) (keysFromList3_sound decode key W 30 [] (by rfl))
  · exact checkedShard3 decode key W 31 [] (by rfl) (keysFromList3_sound decode key W 31 [] (by rfl))
  · exact checkedShard3 decode key W 32 [] (by rfl) (keysFromList3_sound decode key W 32 [] (by rfl))
  · exact checkedShard3 decode key W 33 [] (by rfl) (keysFromList3_sound decode key W 33 [] (by rfl))
  · exact checkedShard3 decode key W 34 [] (by rfl) (keysFromList3_sound decode key W 34 [] (by rfl))
  · exact checkedShard3 decode key W 35 [] (by rfl) (keysFromList3_sound decode key W 35 [] (by rfl))
  · exact checkedShard3 decode key W 36 [] (by rfl) (keysFromList3_sound decode key W 36 [] (by rfl))
  · exact checkedShard3 decode key W 37 [] (by rfl) (keysFromList3_sound decode key W 37 [] (by rfl))
  · exact checkedShard3 decode key W 38 [] (by rfl) (keysFromList3_sound decode key W 38 [] (by rfl))
  · exact checkedShard3 decode key W 39 [] (by rfl) (keysFromList3_sound decode key W 39 [] (by rfl))
  · exact checkedShard3 decode key W 40 [] (by rfl) (keysFromList3_sound decode key W 40 [] (by rfl))
  · exact checkedShard3 decode key W 41 [] (by rfl) (keysFromList3_sound decode key W 41 [] (by rfl))
  · exact checkedShard3 decode key W 42 [] (by rfl) (keysFromList3_sound decode key W 42 [] (by rfl))
  · exact checkedShard3 decode key W 43 [] (by rfl) (keysFromList3_sound decode key W 43 [] (by rfl))
  · exact checkedShard3 decode key W 44 [] (by rfl) (keysFromList3_sound decode key W 44 [] (by rfl))
  · exact checkedShard3 decode key W 45 [] (by rfl) (keysFromList3_sound decode key W 45 [] (by rfl))
  · exact checkedShard3 decode key W 46 [] (by rfl) (keysFromList3_sound decode key W 46 [] (by rfl))
  · exact checkedShard3 decode key W 47 [] (by rfl) (keysFromList3_sound decode key W 47 [] (by rfl))
  · exact checkedShard3 decode key W 48 [] (by rfl) (keysFromList3_sound decode key W 48 [] (by rfl))
  · exact checkedShard3 decode key W 49 [] (by rfl) (keysFromList3_sound decode key W 49 [] (by rfl))
  · exact checkedShard3 decode key W 50 [] (by rfl) (keysFromList3_sound decode key W 50 [] (by rfl))
theorem normalize_cover (g : Fin 3 → G) (hg : DistinctPairs g)
    (hc : Covers (SignedK g)) : ∃ a b c, (a,b,c) ∈ W ∧ Norm3 decode key a b c ∧ SignedK (decode ∘ tuple3 a b c) = SignedK g := by
  obtain ⟨a,b,c,hn,hs⟩ := normalize3 decode key g hg decode_key decode_surj
  refine ⟨a,b,c,?_,hn,hs⟩
  by_contra h
  exact rejected_all a b c hn h (by rw [hs]; exact hc)

theorem no_cover (g : Fin 3 → G) (hg : DistinctPairs g) (hc : Covers (SignedK g)) : False := by
  obtain ⟨a,b,c,hm,_,_⟩ := normalize_cover g hg hc
  simpa [W] using hm



end Erdos934.AbelianSix.ProofData.D6_C51
