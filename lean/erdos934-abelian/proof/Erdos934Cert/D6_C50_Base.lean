/- UNCOMPILED certificate source, exact canonical projection. -/
import AbelianSixRejectCertificateCandidate
namespace Erdos934.AbelianSix.ProofData.D6_C50
abbrev G := ZMod 50
def decode : Fin 50 → G := cyclicDecode 50
def key : G → ℕ := cyclicKey
theorem decode_key : ∀ a, key (decode a)=a.val := cyclic_left
theorem decode_surj : Function.Surjective decode := cyclic_surj
def W : Finset (Fin 50 × Fin 50 × Fin 50) := ([] : List (Fin 50 × Fin 50 × Fin 50)).toFinset
end Erdos934.AbelianSix.ProofData.D6_C50
