/- UNCOMPILED certificate source, exact canonical projection. -/
import AbelianSixRejectCertificateCandidate
namespace Erdos934.AbelianSix.ProofData.D6_C40
abbrev G := ZMod 40
def decode : Fin 40 → G := cyclicDecode 40
def key : G → ℕ := cyclicKey
theorem decode_key : ∀ a, key (decode a)=a.val := cyclic_left
theorem decode_surj : Function.Surjective decode := cyclic_surj
def W : Finset (Fin 40 × Fin 40 × Fin 40) := ([] : List (Fin 40 × Fin 40 × Fin 40)).toFinset
end Erdos934.AbelianSix.ProofData.D6_C40
