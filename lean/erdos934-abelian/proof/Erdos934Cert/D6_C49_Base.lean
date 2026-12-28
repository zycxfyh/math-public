/- UNCOMPILED certificate source, exact canonical projection. -/
import AbelianSixRejectCertificateCandidate
namespace Erdos934.AbelianSix.ProofData.D6_C49
abbrev G := ZMod 49
def decode : Fin 49 → G := cyclicDecode 49
def key : G → ℕ := cyclicKey
theorem decode_key : ∀ a, key (decode a)=a.val := cyclic_left
theorem decode_surj : Function.Surjective decode := cyclic_surj
def W : Finset (Fin 49 × Fin 49 × Fin 49) := ([] : List (Fin 49 × Fin 49 × Fin 49)).toFinset
end Erdos934.AbelianSix.ProofData.D6_C49
