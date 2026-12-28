/- UNCOMPILED certificate source, exact canonical projection. -/
import AbelianSixRejectCertificateCandidate
namespace Erdos934.AbelianSix.ProofData.D6_N1_5_10
abbrev G := ThreeCyclic 1 5 10
def decode : Fin 50 → G := prodDecode 1 5 10
def key : G → ℕ := prodKey
theorem decode_key : ∀ a, key (decode a)=a.val := by decide
theorem decode_surj : Function.Surjective decode := prod_surj decode_key
def W : Finset (Fin 50 × Fin 50 × Fin 50) := ([] : List (Fin 50 × Fin 50 × Fin 50)).toFinset
end Erdos934.AbelianSix.ProofData.D6_N1_5_10
