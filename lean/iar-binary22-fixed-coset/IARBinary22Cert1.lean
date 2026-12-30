import IARBinary22Witness
namespace IARBinary22
theorem cert2 : ∀ u : Fin 128, u ≠ 0 → WitnessGood 2 u := by decide +kernel
theorem cert3 : ∀ u : Fin 128, u ≠ 0 → WitnessGood 3 u := by decide +kernel
end IARBinary22
