/- UNCOMPILED certificate source, exact canonical projection. -/
import AbelianSixRejectCertificateCandidate
namespace Erdos934.AbelianSix.ProofData.D6_N2_2_10
abbrev G := ThreeCyclic 2 2 10
def decode : Fin 40 → G := prodDecode 2 2 10
def key : G → ℕ := prodKey
theorem decode_key : ∀ a, key (decode a)=a.val := by decide
theorem decode_surj : Function.Surjective decode := prod_surj decode_key
def W : Finset (Fin 40 × Fin 40 × Fin 40) := ([] : List (Fin 40 × Fin 40 × Fin 40)).toFinset
end Erdos934.AbelianSix.ProofData.D6_N2_2_10
