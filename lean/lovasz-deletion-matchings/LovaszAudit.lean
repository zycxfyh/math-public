import LovaszCount
namespace LovaszMin
open Classical
noncomputable section
universe u

/-- Literal edge-subgraph perfect-matching formulation on an arbitrary
finite vertex type. Each of the three deletion sets may be empty,
a singleton, or equal to another. -/
theorem exact_smaller_count {V : Type u} [Fintype V]
    (G : SimpleGraph V) (Z : Fin 3 → Finset V)
    (hn : Fintype.card V < 7) (hZ : ∀ i, (Z i).card ≤ 1)
    (ha : ∀ i, NativeMatchingGraph G (Z i))
    (hm : ∀ a b, G.Adj a b → ∃ i,
      ¬ NativeMatchingGraph (nativeRemove G a b) (Z i)) :
    (Finset.univ.filter (fun v => 3 ≤ G.degree v)).card ≤ 1 := by
  apply native_small_count G Z hZ hn
  · intro i
    exact (nativePerfect_iff_matchingGraph G (Z i)).mpr (ha i)
  · intro a b h
    obtain ⟨i,hi⟩ := hm a b h
    exact ⟨i,fun h => hi ((nativePerfect_iff_matchingGraph _ _).mp h)⟩

theorem exact_seven_count :
    ∃ (G : SimpleGraph (Fin 7)) (Z : Fin 3 → Finset (Fin 7)),
      (∀ i, (Z i).card ≤ 1) ∧
      (∀ i, NativeMatchingGraph G (Z i)) ∧
      (∀ a b, G.Adj a b → ∃ i,
        ¬ NativeMatchingGraph (nativeRemove G a b) (Z i)) ∧
      ¬ NativeBipartite G ∧
      1 < (Finset.univ.filter (fun v => 3 ≤ G.degree v)).card := by
  obtain ⟨G,Z,hZ,ha,hm,hb,hv⟩ := native_seven_count
  refine ⟨G,Z,hZ,?_,?_,hb,hv⟩
  · intro i
    exact (nativePerfect_iff_matchingGraph G (Z i)).mp (ha i)
  · intro a b h
    obtain ⟨i,hi⟩ := hm a b h
    exact ⟨i,fun h => hi ((nativePerfect_iff_matchingGraph _ _).mpr h)⟩

#check exact_smaller_count
#check exact_seven_count
#print axioms exact_smaller_count
#print axioms exact_seven_count
#print axioms native_small_count
#print axioms native_seven_count
#print axioms nativePerfect_iff_matchingGraph
#print axioms lovasz_minimum_seven
end
end LovaszMin
