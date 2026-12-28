/- UNCOMPILED certificate source, exact canonical projection. -/
import AbelianSixRejectCertificateCandidate
namespace Erdos934.AbelianSix.ProofData.D6_N1_7_7
abbrev G := ThreeCyclic 1 7 7
def decode : Fin 49 → G := prodDecode 1 7 7
def key : G → ℕ := prodKey
theorem decode_key : ∀ a, key (decode a)=a.val := by decide
theorem decode_surj : Function.Surjective decode := prod_surj decode_key
def W : Finset (Fin 49 × Fin 49 × Fin 49) := ([] : List (Fin 49 × Fin 49 × Fin 49)).toFinset
end Erdos934.AbelianSix.ProofData.D6_N1_7_7
