/- UNCOMPILED certificate source, exact canonical projection. -/
import AbelianSixRejectCertificateCandidate
namespace Erdos934.AbelianSix.ProofData.D6_C46
abbrev G := ZMod 46
def decode : Fin 46 → G := cyclicDecode 46
def key : G → ℕ := cyclicKey
theorem decode_key : ∀ a, key (decode a)=a.val := cyclic_left
theorem decode_surj : Function.Surjective decode := cyclic_surj
def W : Finset (Fin 46 × Fin 46 × Fin 46) := ([] : List (Fin 46 × Fin 46 × Fin 46)).toFinset
end Erdos934.AbelianSix.ProofData.D6_C46
