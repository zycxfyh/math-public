/- UNCOMPILED certificate source, exact canonical projection. -/
import AbelianSixRejectCertificateCandidate
namespace Erdos934.AbelianSix.ProofData.D6_C51
abbrev G := ZMod 51
def decode : Fin 51 → G := cyclicDecode 51
def key : G → ℕ := cyclicKey
theorem decode_key : ∀ a, key (decode a)=a.val := cyclic_left
theorem decode_surj : Function.Surjective decode := cyclic_surj
def W : Finset (Fin 51 × Fin 51 × Fin 51) := ([] : List (Fin 51 × Fin 51 × Fin 51)).toFinset
end Erdos934.AbelianSix.ProofData.D6_C51
