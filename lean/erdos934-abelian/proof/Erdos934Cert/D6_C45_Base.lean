/- UNCOMPILED certificate source, exact canonical projection. -/
import AbelianSixRejectCertificateCandidate
namespace Erdos934.AbelianSix.ProofData.D6_C45
abbrev G := ZMod 45
def decode : Fin 45 → G := cyclicDecode 45
def key : G → ℕ := cyclicKey
theorem decode_key : ∀ a, key (decode a)=a.val := cyclic_left
theorem decode_surj : Function.Surjective decode := cyclic_surj
def W : Finset (Fin 45 × Fin 45 × Fin 45) := ([] : List (Fin 45 × Fin 45 × Fin 45)).toFinset
end Erdos934.AbelianSix.ProofData.D6_C45
