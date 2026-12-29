import WildRamseyDeletionCompose

namespace WildRamseyDeletionCompose
open Classical Filter Topology WildRamseyOrderedBlocks WildRamseyRootedStrip
open WildRamseySameColour WildRamseyOriginalDensity WildRamseyTwoLayer
open WildRamseyLeafAttachment WildRamseyLeafTransfer WildRamseyLeafLimit
open WildRamseyUniversalStrip WildRamseyUniversalAmalgam WildRamseyRecurrenceLimit
noncomputable section

variable {Y Z : Type*} [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]

/-- Actual structural two-stage transfer: no redundant isolate,
size, or existence-of-edge premises on the induced intermediate. -/
theorem amalgam_leaf_pointwise_native (H : SimpleGraph Z) (G : SimpleGraph Y) (C : Finset Y)
    (hLeaf : LeafTail G C Finset.univ)
    (hh : 2≤Fintype.card Z) (hroot : ∃r,Universal H r)
    (U : Finset (C : Set Y)) (hAm : Amalgam H (G.induce (C : Set Y)) Finset.univ U)
    (hExp : ∀n,2^n+1≤R H n)
    (hbase : Tendsto (fun n=>B H (n+1)/A H (n+1)) atTop (𝓝 1)) :
    Tendsto (fun n=>B G (n+1)/A G (n+1)) atTop (𝓝 1) := by
  letI : Nonempty Z := Fintype.card_pos_iff.mp (by omega)
  let z : Z := Classical.choice inferInstance
  obtain ⟨w,hw⟩:=universal_noIso H hh hroot z
  exact pointwise_of_same_colour G H (composed_seed_copy H G C U hAm) ⟨z,w,hw⟩
    (amalgamLeafBudget H G C)
    (fun n=>(amalgam_leaf_R_bound_native H G C hLeaf hh hroot U hAm n).2) hExp hbase

/-- Direct original pointwise stability from a verified one-apex-forest
seed, arbitrary valid universal-role copy amalgamations, then arbitrary
valid leaf attachments. Neither extension need remain matching-immune. -/
theorem apex_amalgam_leaf_pointwise (H : SimpleGraph Z) (G : SimpleGraph Y) (C : Finset Y)
    (hLeaf : LeafTail G C Finset.univ)
    (hh : 2≤Fintype.card Z) (hroot : ∃r,Universal H r)
    (U : Finset (C : Set Y)) (hAm : Amalgam H (G.induce (C : Set Y)) Finset.univ U)
    (a : Z) (ha : (H.induce {y|y≠a}).IsAcyclic)
    (hm : 2≤Fintype.card {y : Z // y≠a})
    (hn : Nonbipartite H) (hi : MatchingImmune H) :
    Tendsto (fun n=>Real.log (W G (n+1):ℝ)/Real.log (R G (n+1):ℝ)) atTop (𝓝 1) :=
  amalgam_leaf_pointwise_native H G C hLeaf hh hroot U hAm
    (exponential_R H hn hi) (WildRamseyApexForest.apex_forest_pointwise H a ha hm hn hi)

/-- The exponential ordinary lower bound transfers from the seed without
any immunity hypothesis on either extension. -/
theorem amalgam_leaf_exponential (H : SimpleGraph Z) (G : SimpleGraph Y) (C : Finset Y)
    (U : Finset (C : Set Y)) (hAm : Amalgam H (G.induce (C : Set Y)) Finset.univ U)
    (hExp : ∀n,2^n+1≤R H n) (n:ℕ) : 2^n+1≤R G n :=
  (hExp n).trans (copy_numbers G H (composed_seed_copy H G C U hAm) n).1

/-- Penalty comparison: applying a single same-palette transfer after
composing sparse deletions is strictly sharper than the product of the
two transfer factors if both budgets and the palette size are positive.
This is an exact arithmetic comparison, not a claim of optimality. -/
theorem additive_factor_strict (k c d : ℕ) (hk:0<k) (hc:0<c) (hd:0<d) :
    2*(k*(c+d))+1 < (2*(k*c)+1)*(2*(k*d)+1) := by
  have he : (2*(k*c)+1)*(2*(k*d)+1) = (2*(k*(c+d))+1)+(2*(k*c))*(2*(k*d)) := by ring
  rw [he]
  have hpos : 0<(2*(k*c))*(2*(k*d)) := Nat.mul_pos
    (Nat.mul_pos (by decide) (Nat.mul_pos hk hc)) (Nat.mul_pos (by decide) (Nat.mul_pos hk hd))
  omega

#print axioms amalgam_leaf_pointwise_native
#print axioms apex_amalgam_leaf_pointwise
#print axioms amalgam_leaf_exponential
#print axioms additive_factor_strict
end
end WildRamseyDeletionCompose
