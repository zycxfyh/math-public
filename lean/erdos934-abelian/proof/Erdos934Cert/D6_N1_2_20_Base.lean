/- UNCOMPILED certificate source, exact canonical projection. -/
import AbelianSixRejectCertificateCandidate
namespace Erdos934.AbelianSix.ProofData.D6_N1_2_20
abbrev G := ThreeCyclic 1 2 20
def decode : Fin 40 → G := prodDecode 1 2 20
def key : G → ℕ := prodKey
theorem decode_key : ∀ a, key (decode a)=a.val := by decide
theorem decode_surj : Function.Surjective decode := prod_surj decode_key
def W : Finset (Fin 40 × Fin 40 × Fin 40) := ([] : List (Fin 40 × Fin 40 × Fin 40)).toFinset
end Erdos934.AbelianSix.ProofData.D6_N1_2_20
