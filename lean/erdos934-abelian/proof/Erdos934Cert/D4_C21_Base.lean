/- UNCOMPILED certificate source, exact canonical projection. -/
import AbelianSixRejectCertificateCandidate
namespace Erdos934.AbelianSix.ProofData.D4_C21
abbrev G := ZMod 21
def decode : Fin 21 → G := cyclicDecode 21
def key : G → ℕ := cyclicKey
theorem decode_key : ∀ a, key (decode a)=a.val := cyclic_left
theorem decode_surj : Function.Surjective decode := cyclic_surj
def W : Finset (Fin 21 × Fin 21) := ([(1,6),(1,8),(2,5),(2,9),(3,4),(3,10),(4,10),(5,9),(6,8)] : List (Fin 21 × Fin 21)).toFinset
end Erdos934.AbelianSix.ProofData.D4_C21
