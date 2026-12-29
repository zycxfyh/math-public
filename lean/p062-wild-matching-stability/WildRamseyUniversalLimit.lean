import WildRamseyUniversalAmalgam
import WildRamseyLeafLimit

namespace WildRamseyUniversalLimit
open Classical Filter Topology WildRamseyOrderedBlocks WildRamseySameColour
open WildRamseyOriginalDensity WildRamseyTwoLayer WildRamseyRecurrenceLimit
open WildRamseyLeafTransfer WildRamseyLeafLimit
open WildRamseyUniversalStrip WildRamseyUniversalAmalgam
noncomputable section
variable {Z Y : Type*} [Fintype Z] [DecidableEq Z] [Fintype Y] [DecidableEq Y]

/-- Exact same-palette comparison: c=(|G|-|H|)(|H|-1). No colour expansion,
no assumed block-cut classification and no extra matching restriction. -/
theorem amalgam_R_bound (H : SimpleGraph Z) (G : SimpleGraph Y)
    (hsize : 2≤Fintype.card Z) (hroot : ∃r,Universal H r)
    (U : Finset Y) (h : Amalgam H G Finset.univ U) (n : ℕ) :
    R H n≤R G n ∧
    R G n≤(2*((n+1)*((Fintype.card Y-Fintype.card Z)*(Fintype.card Z-1)))+1)*(R H n-1)+1 := by
  letI : Nonempty Z := Fintype.card_pos_iff.mp (by omega)
  have hr := WildRamseyThreshold.ramsey_positive H (n+1) (R H n) (by omega) (R_least H n).1
  refine ⟨(copy_numbers G H (seed_copy H G h) n).1,(R_least G n).2 ?_⟩
  exact transfer_from_deletion G H (n+1) (R H n)
    ((Fintype.card Y-Fintype.card Z)*(Fintype.card Z-1)) hr
    (fun F hf=>sparse_amalgam H G F hsize hroot U h hf) (R_least H n).1

theorem amalgam_pointwise (H : SimpleGraph Z) (G : SimpleGraph Y)
    (hsize : 2≤Fintype.card Z) (hroot : ∃r,Universal H r)
    (U : Finset Y) (h : Amalgam H G Finset.univ U)
    (hedge : ∃x y,H.Adj x y)
    (hExp : ∀n,2^n+1≤R H n)
    (hbase : Tendsto (fun n=>B H (n+1)/A H (n+1)) atTop (𝓝 1)) :
    Tendsto (fun n=>B G (n+1)/A G (n+1)) atTop (𝓝 1) :=
  pointwise_of_same_colour G H (seed_copy H G h) hedge
    ((Fintype.card Y-Fintype.card Z)*(Fintype.card Z-1))
    (fun n=>(amalgam_R_bound H G hsize hroot U h n).2) hExp hbase

/-- Transfer all-index original stability from a matching-immune
one-apex-forest seed along any exact universal-role amalgamation. -/
theorem apex_amalgam_pointwise (H : SimpleGraph Z) (G : SimpleGraph Y)
    (hsize : 2≤Fintype.card Z) (hroot : ∃r,Universal H r)
    (U : Finset Y) (h : Amalgam H G Finset.univ U) (a : Z)
    (ha : (H.induce {y|y≠a}).IsAcyclic)
    (hm : 2≤Fintype.card {y : Z // y≠a})
    (hn : Nonbipartite H) (hi : MatchingImmune H) :
    Tendsto (fun n=>Real.log (W G (n+1):ℝ)/Real.log (R G (n+1):ℝ)) atTop (𝓝 1) := by
  obtain ⟨x,y,hxy,_⟩ := hn (fun _=>false)
  exact amalgam_pointwise H G hsize hroot U h ⟨x,y,hxy⟩ (exponential_R H hn hi)
    (WildRamseyApexForest.apex_forest_pointwise H a ha hm hn hi)

/-- Arbitrary subsequent leaf attachments reuse the very same analytic
transfer; there is no need for H, or its amalgamated extension, to remain
matching-immune. This lemma supplies the ordinary exponential lower
bound inherited by the latter. -/
theorem amalgam_exponential (H : SimpleGraph Z) (G : SimpleGraph Y)
    (U : Finset Y) (h : Amalgam H G Finset.univ U)
    (hExp : ∀n,2^n+1≤R H n) (n : ℕ) : 2^n+1≤R G n :=
  (hExp n).trans (copy_numbers G H (seed_copy H G h) n).1

#check apex_amalgam_pointwise
#print axioms amalgam_R_bound
#print axioms amalgam_pointwise
#print axioms apex_amalgam_pointwise
#print axioms amalgam_exponential
end
end WildRamseyUniversalLimit
