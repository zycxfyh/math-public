/- UNCOMPILED certificate source, exact canonical projection. -/
import AbelianSixRejectCertificateCandidate
namespace Erdos934.AbelianSix.ProofData.D6_N1_4_12
abbrev G := ThreeCyclic 1 4 12
def decode : Fin 48 → G := prodDecode 1 4 12
def key : G → ℕ := prodKey
theorem decode_key : ∀ a, key (decode a)=a.val := by decide
theorem decode_surj : Function.Surjective decode := prod_surj decode_key
def W : Finset (Fin 48 × Fin 48 × Fin 48) := ([] : List (Fin 48 × Fin 48 × Fin 48)).toFinset
end Erdos934.AbelianSix.ProofData.D6_N1_4_12
