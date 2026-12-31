import IARBinary22Witness
namespace IARBinary22
theorem cert0 : ∀ u : Fin 128, u ≠ 0 → WitnessGood 0 u := by decide +kernel
theorem cert1 : ∀ u : Fin 128, u ≠ 0 → WitnessGood 1 u := by decide +kernel
end IARBinary22
