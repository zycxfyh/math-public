/- UNCOMPILED certificate source, exact canonical projection. -/
import AbelianSixRejectCertificateCandidate
namespace Erdos934.AbelianSix.ProofData.D6_C43
abbrev G := ZMod 43
def decode : Fin 43 → G := cyclicDecode 43
def key : G → ℕ := cyclicKey
theorem decode_key : ∀ a, key (decode a)=a.val := cyclic_left
theorem decode_surj : Function.Surjective decode := cyclic_surj
def W : Finset (Fin 43 × Fin 43 × Fin 43) := ([] : List (Fin 43 × Fin 43 × Fin 43)).toFinset
end Erdos934.AbelianSix.ProofData.D6_C43
