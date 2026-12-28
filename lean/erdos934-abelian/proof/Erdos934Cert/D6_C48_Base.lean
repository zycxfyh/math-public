/- UNCOMPILED certificate source, exact canonical projection. -/
import AbelianSixRejectCertificateCandidate
namespace Erdos934.AbelianSix.ProofData.D6_C48
abbrev G := ZMod 48
def decode : Fin 48 → G := cyclicDecode 48
def key : G → ℕ := cyclicKey
theorem decode_key : ∀ a, key (decode a)=a.val := cyclic_left
theorem decode_surj : Function.Surjective decode := cyclic_surj
def W : Finset (Fin 48 × Fin 48 × Fin 48) := ([] : List (Fin 48 × Fin 48 × Fin 48)).toFinset
end Erdos934.AbelianSix.ProofData.D6_C48
