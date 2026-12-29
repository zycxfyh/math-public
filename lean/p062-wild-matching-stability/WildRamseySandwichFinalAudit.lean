import WildRamseyPolySandwich
import WildRamseySandwichAudit
import WildRamseyDeletionComposeAudit

namespace WildRamseySandwichFinalAudit
open Classical Filter Topology WildRamseyOrderedBlocks WildRamseyOriginalDensity
open WildRamseyUniversalStrip WildRamseyUniversalAmalgam WildRamseyLeafAttachment
open WildRamseyLeafLimit WildRamseyLeafTransfer WildRamseySameColour
open WildRamseySandwich WildRamseyPolySandwich WildRamseyDeletionCompose
open WildRamseyRecurrenceLimit
noncomputable section
variable {Z Y X T : Type*} [Fintype Z] [DecidableEq Z] [Fintype Y] [DecidableEq Y]
  [Fintype X] [DecidableEq X] [Fintype T] [DecidableEq T]

/-- Arbitrarily different vertex types in successive genuine ordinary
Ramsey comparisons. Constants multiply and fixed polynomial degrees add. -/
theorem compose_poly_bounds (H:SimpleGraph Z) (J:SimpleGraph T) (F:SimpleGraph X)
    (c e d f:ℕ)
    (h1:∀ n,R J n≤c*(n+1)^d*R H n)
    (h2:∀ n,R F n≤e*(n+1)^f*R J n) :
    ∀ n,R F n≤(c*e)*(n+1)^(d+f)*R H n := by
  intro n
  calc
    R F n ≤ e*(n+1)^f*R J n := h2 n
    _ ≤ e*(n+1)^f*(c*(n+1)^d*R H n) := Nat.mul_le_mul_left _ (h1 n)
    _ = (c*e)*(n+1)^(d+f)*R H n := by rw [pow_add];ring

theorem sandwich_poly_two_step (H:SimpleGraph Z) (G:SimpleGraph Y)
    (J:SimpleGraph T) (F:SimpleGraph X) (he:Embeds H G) (hgf:Embeds G F)
    (hedge:∃ x y,H.Adj x y) (c e d f:ℕ) (hc:0<c) (he':0<e)
    (h1:∀ n,R J n≤c*(n+1)^d*R H n)
    (h2:∀ n,R F n≤e*(n+1)^f*R J n)
    (hExp:∀ n,2^n+1≤R H n)
    (hbase:Tendsto (fun n=>B H (n+1)/A H (n+1)) atTop (𝓝 1)) :
    Tendsto (fun n=>B G (n+1)/A G (n+1)) atTop (𝓝 1) :=
  sandwich_poly_pointwise H G F he hgf hedge (c*e) (d+f) (Nat.mul_pos hc he')
    (compose_poly_bounds H J F c e d f h1 h2) hExp hbase

/-- The additive two-stage supergraph bound transports stability to any
intermediate copy, even when it is neither a full homogeneous amalgam
nor itself an attachment extension. No extra graph conditions on G. -/
theorem amalgam_leaf_subgraph_pointwise (H:SimpleGraph Z) (G:SimpleGraph Y)
    (F:SimpleGraph X) (he:Embeds H G) (hgf:Embeds G F)
    (C:Finset X) (hLeaf:LeafTail F C Finset.univ)
    (hh:2≤Fintype.card Z) (hroot:∃ r,Universal H r)
    (U:Finset (C:Set X)) (hAm:Amalgam H (F.induce (C:Set X)) Finset.univ U)
    (hExp:∀ n,2^n+1≤R H n)
    (hbase:Tendsto (fun n=>B H (n+1)/A H (n+1)) atTop (𝓝 1)) :
    Tendsto (fun n=>B G (n+1)/A G (n+1)) atTop (𝓝 1) := by
  letI : Nonempty Z := Fintype.card_pos_iff.mp (by omega)
  let z : Z:=Classical.choice inferInstance
  obtain ⟨w,hw⟩:=universal_noIso H hh hroot z
  exact sandwich_pointwise H G F he hgf ⟨z,w,hw⟩ (amalgamLeafBudget H F C)
    (fun n=>(amalgam_leaf_R_bound_native H F C hLeaf hh hroot U hAm n).2)
    hExp hbase

open WildRamseyUniversalAudit

/-- Positive native consumer of the cross-composed theorem: a distinct
9-point mixed intermediate embeds into the 11-vertex two-stage example.
All copy embeddings are actual vertex maps. -/
theorem mixed_into_mixed_leaf :
    Embeds WildRamseySandwichAudit.mixed (WildRamseyDeletionComposeAudit.mixedGraph false) :=
  ⟨fun x=>Sum.inl x.val,fun _ _ h=>Subtype.ext (Sum.inl.inj h),fun _ _ h=>h⟩

theorem mixed_through_additive_supergraph :
    Tendsto (fun n=>Real.log (W WildRamseySandwichAudit.mixed (n+1):ℝ)/
      Real.log (R WildRamseySandwichAudit.mixed (n+1):ℝ)) atTop (𝓝 1) :=
  amalgam_leaf_subgraph_pointwise diamond WildRamseySandwichAudit.mixed
    (WildRamseyDeletionComposeAudit.mixedGraph false)
    WildRamseySandwichAudit.diamond_into_mixed mixed_into_mixed_leaf
    WildRamseyDeletionComposeAudit.core WildRamseyDeletionComposeAudit.mixed_leaf
    (by simp) ⟨0,diamond_u0⟩ (WildRamseyDeletionComposeAudit.mixedRoles false)
    (WildRamseyDeletionComposeAudit.mixed_amalgam false)
    (exponential_R diamond diamond_nonbipartite diamond_immune)
    (WildRamseyApexForest.apex_forest_pointwise diamond 0 diamond_apex (by simp)
      diamond_nonbipartite diamond_immune)

#check sandwich_of_log_equivalence
#check poly_log_equivalence
#check sandwich_poly_pointwise
#check amalgam_leaf_subgraph_pointwise
#check WildRamseySandwichAudit.mixed_pointwise_original
#print axioms sandwich_of_log_equivalence
#print axioms poly_log_equivalence
#print axioms sandwich_poly_pointwise
#print axioms compose_poly_bounds
#print axioms sandwich_poly_two_step
#print axioms amalgam_leaf_subgraph_pointwise
#print axioms mixed_through_additive_supergraph
#print axioms WildRamseySandwichAudit.mixed_not_full_diamond_amalgam
#print axioms WildRamseySandwichAudit.mixed_no_apex
#print axioms WildRamseySandwichAudit.mixed_pointwise_original

end
end WildRamseySandwichFinalAudit
