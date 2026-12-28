/- UNCOMPILED certificate source, exact canonical projection. -/
import AbelianSixRejectCertificateCandidate
namespace Erdos934.AbelianSix.ProofData.D6_C42
abbrev G := ZMod 42
def decode : Fin 42 → G := cyclicDecode 42
def key : G → ℕ := cyclicKey
theorem decode_key : ∀ a, key (decode a)=a.val := cyclic_left
theorem decode_surj : Function.Surjective decode := cyclic_surj
def W : Finset (Fin 42 × Fin 42 × Fin 42) := ([] : List (Fin 42 × Fin 42 × Fin 42)).toFinset
end Erdos934.AbelianSix.ProofData.D6_C42
