/- UNCOMPILED certificate source, exact canonical projection. -/
import AbelianSixRejectCertificateCandidate
namespace Erdos934.AbelianSix.ProofData.D6_C44
abbrev G := ZMod 44
def decode : Fin 44 → G := cyclicDecode 44
def key : G → ℕ := cyclicKey
theorem decode_key : ∀ a, key (decode a)=a.val := cyclic_left
theorem decode_surj : Function.Surjective decode := cyclic_surj
def W : Finset (Fin 44 × Fin 44 × Fin 44) := ([] : List (Fin 44 × Fin 44 × Fin 44)).toFinset
end Erdos934.AbelianSix.ProofData.D6_C44
