/- UNCOMPILED certificate source, exact canonical projection. -/
import AbelianSixRejectCertificateCandidate
namespace Erdos934.AbelianSix.ProofData.D6_C41
abbrev G := ZMod 41
def decode : Fin 41 → G := cyclicDecode 41
def key : G → ℕ := cyclicKey
theorem decode_key : ∀ a, key (decode a)=a.val := cyclic_left
theorem decode_surj : Function.Surjective decode := cyclic_surj
def W : Finset (Fin 41 × Fin 41 × Fin 41) := ([] : List (Fin 41 × Fin 41 × Fin 41)).toFinset
end Erdos934.AbelianSix.ProofData.D6_C41
