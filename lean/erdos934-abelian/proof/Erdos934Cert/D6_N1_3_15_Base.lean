/- UNCOMPILED certificate source, exact canonical projection. -/
import AbelianSixRejectCertificateCandidate
namespace Erdos934.AbelianSix.ProofData.D6_N1_3_15
abbrev G := ThreeCyclic 1 3 15
def decode : Fin 45 → G := prodDecode 1 3 15
def key : G → ℕ := prodKey
theorem decode_key : ∀ a, key (decode a)=a.val := by decide
theorem decode_surj : Function.Surjective decode := prod_surj decode_key
def W : Finset (Fin 45 × Fin 45 × Fin 45) := ([] : List (Fin 45 × Fin 45 × Fin 45)).toFinset
end Erdos934.AbelianSix.ProofData.D6_N1_3_15
