/- UNCOMPILED certificate source, exact canonical projection. -/
import AbelianSixRejectCertificateCandidate
namespace Erdos934.AbelianSix.ProofData.D6_C47
abbrev G := ZMod 47
def decode : Fin 47 → G := cyclicDecode 47
def key : G → ℕ := cyclicKey
theorem decode_key : ∀ a, key (decode a)=a.val := cyclic_left
theorem decode_surj : Function.Surjective decode := cyclic_surj
def W : Finset (Fin 47 × Fin 47 × Fin 47) := ([] : List (Fin 47 × Fin 47 × Fin 47)).toFinset
end Erdos934.AbelianSix.ProofData.D6_C47
