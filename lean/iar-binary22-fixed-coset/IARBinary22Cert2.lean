import IARBinary22Witness
namespace IARBinary22
theorem cert4 : ∀ u : Fin 128, u ≠ 0 → WitnessGood 4 u := by decide +kernel
theorem cert5 : ∀ u : Fin 128, u ≠ 0 → WitnessGood 5 u := by decide +kernel
end IARBinary22
