import IARBinary22Witness
namespace IARBinary22
theorem cert6 : ∀ u : Fin 128, u ≠ 0 → WitnessGood 6 u := by decide +kernel
theorem cert7 : ∀ u : Fin 128, u ≠ 0 → WitnessGood 7 u := by decide +kernel
end IARBinary22
