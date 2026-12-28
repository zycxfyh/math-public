/- UNCOMPILED certificate source, exact canonical projection. -/
import AbelianSixRejectCertificateCandidate
namespace Erdos934.AbelianSix.ProofData.D6_N1_2_22
abbrev G := ThreeCyclic 1 2 22
def decode : Fin 44 → G := prodDecode 1 2 22
def key : G → ℕ := prodKey
theorem decode_key : ∀ a, key (decode a)=a.val := by decide
theorem decode_surj : Function.Surjective decode := prod_surj decode_key
def W : Finset (Fin 44 × Fin 44 × Fin 44) := ([] : List (Fin 44 × Fin 44 × Fin 44)).toFinset
end Erdos934.AbelianSix.ProofData.D6_N1_2_22
