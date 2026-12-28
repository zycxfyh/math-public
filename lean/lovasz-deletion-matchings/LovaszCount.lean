import LovaszNative

namespace LovaszMin
noncomputable section
open Classical

/-- nativeDegree is definitionally the neighbor count, and agrees
with Mathlib's degree. The finite-neighbor instances are Mathlib's. -/
theorem nativeDegree_eq_mathlib {V : Type*} [Fintype V]
    (G : SimpleGraph V) (v : V) : nativeDegree G v = G.degree v := by
  unfold nativeDegree
  rw [← G.neighborFinset_eq_filter]
  exact G.card_neighborFinset_eq_degree v

/-- Exact translation of the numeric conjectured bound r^3*C(t,3)=1
for r=1,t=3. Unlike graph nonbipartiteness, this is a counted defect. -/
theorem violation_count_iff {V : Type*} [Fintype V] (G : SimpleGraph V) :
    NativeViolates G ↔
      1 < (Finset.univ.filter (fun v => 3 ≤ G.degree v)).card := by
  rw [Finset.one_lt_card]
  constructor
  · rintro ⟨u,v,huv,hu,hv⟩
    exact ⟨u,by simpa [← nativeDegree_eq_mathlib] using hu,
      v,by simpa [← nativeDegree_eq_mathlib] using hv,huv⟩
  · rintro ⟨u,hu,v,hv,huv⟩
    exact ⟨u,v,huv,by simpa [nativeDegree_eq_mathlib] using hu,
      by simpa [nativeDegree_eq_mathlib] using hv⟩

theorem native_small_count {V : Type*} [Fintype V] (G : SimpleGraph V)
    (Z : Fin 3 → Finset V) (hZ : ∀ i, (Z i).card ≤ 1)
    (hn : Fintype.card V < 7) (ha : NativeAdmissible G Z)
    (hm : NativeMinimal G Z) :
    (Finset.univ.filter (fun v => 3 ≤ G.degree v)).card ≤ 1 := by
  apply Nat.le_of_not_gt
  intro hv
  exact native_no_smaller G Z hZ hn ha hm ((violation_count_iff G).mpr hv)

theorem native_seven_count :
    ∃ (G : SimpleGraph (Fin 7)) (Z : Fin 3 → Finset (Fin 7)),
      (∀ i, (Z i).card ≤ 1) ∧ NativeAdmissible G Z ∧ NativeMinimal G Z ∧
      ¬ NativeBipartite G ∧
      1 < (Finset.univ.filter (fun v => 3 ≤ G.degree v)).card := by
  obtain ⟨G,Z,hZ,ha,hm,hb,hv⟩ := native_seven
  exact ⟨G,Z,hZ,ha,hm,hb,(violation_count_iff G).mp hv⟩

#print axioms nativeDegree_eq_mathlib
#print axioms violation_count_iff
#print axioms native_small_count
#print axioms native_seven_count

end
end LovaszMin