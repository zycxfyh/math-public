import WildRamseyUniversalLimit

namespace WildRamseySandwich
open Classical Filter Topology WildRamseyOrderedBlocks
open WildRamseyOriginalDensity WildRamseyLeafAttachment WildRamseyLeafTransfer
open WildRamseyLeafLimit WildRamseyUniversalStrip WildRamseyUniversalAmalgam
open WildRamseyUniversalLimit
noncomputable section
variable {Z Y X : Type*} [Fintype Z] [DecidableEq Z] [Fintype Y] [DecidableEq Y]
  [Fintype X] [DecidableEq X]

/-- Genuine subgraph-copy sandwich: H need not be an induced subgraph of
G, nor G of F. The finite R comparison is inherited from the supergraph
without a new embedding, sparsification, or analytic argument. -/
theorem sandwich_pointwise (H : SimpleGraph Z) (G : SimpleGraph Y)
    (F : SimpleGraph X) (he : Embeds H G) (hgf : Embeds G F)
    (hedge : ∃x y,H.Adj x y) (b : ℕ)
    (hR : ∀ n,R F n≤(2*((n+1)*b)+1)*(R H n-1)+1)
    (hExp : ∀ n,2^n+1≤R H n)
    (hbase : Tendsto (fun n=>B H (n+1)/A H (n+1)) atTop (𝓝 1)) :
    Tendsto (fun n=>B G (n+1)/A G (n+1)) atTop (𝓝 1) :=
  pointwise_of_same_colour G H he hedge b
    (fun n=>(copy_numbers F G hgf n).1.trans (hR n)) hExp hbase

theorem amalgam_subgraph_pointwise (H : SimpleGraph Z) (G : SimpleGraph Y)
    (F : SimpleGraph X) (he : Embeds H G) (hgf : Embeds G F)
    (hsize : 2≤Fintype.card Z) (hroot : ∃r,Universal H r)
    (U : Finset X) (hF : Amalgam H F Finset.univ U)
    (hedge : ∃x y,H.Adj x y)
    (hExp : ∀n,2^n+1≤R H n)
    (hbase : Tendsto (fun n=>B H (n+1)/A H (n+1)) atTop (𝓝 1)) :
    Tendsto (fun n=>B G (n+1)/A G (n+1)) atTop (𝓝 1) :=
  sandwich_pointwise H G F he hgf hedge
    ((Fintype.card X-Fintype.card Z)*(Fintype.card Z-1))
    (fun n=>(amalgam_R_bound H F hsize hroot U hF n).2) hExp hbase

theorem leaf_subgraph_pointwise (G : SimpleGraph Y) (F : SimpleGraph X)
    (C : Finset X) (hC : C.Nonempty) (hsize : 2≤Fintype.card X)
    (hnoIso : ∀x : (C : Set X),∃y : (C : Set X),(F.induce (C : Set X)).Adj x y)
    (hF : LeafTail F C Finset.univ)
    (he : Embeds (F.induce (C : Set X)) G) (hgf : Embeds G F)
    (hExp : ∀n,2^n+1≤R (F.induce (C : Set X)) n)
    (hbase : Tendsto (fun n=>B (F.induce (C : Set X)) (n+1)/
      A (F.induce (C : Set X)) (n+1)) atTop (𝓝 1)) :
    Tendsto (fun n=>B G (n+1)/A G (n+1)) atTop (𝓝 1) := by
  obtain ⟨u,hu⟩ := hC
  obtain ⟨v,hv⟩ := hnoIso ⟨u,hu⟩
  exact sandwich_pointwise _ G F he hgf ⟨_,_,hv⟩ (Fintype.card X-2)
    (fun n=>(leaf_R_bound F C ⟨u,hu⟩ hsize hnoIso hF n).2) hExp hbase

/-- More general, exact logarithmic sandwich. Ordinary log-equivalence
between H and F suffices, irrespective of the rate or how many transfers
were composed. The nontrivial H edge makes every log denominator positive.
This can consume a fixed-degree polynomial bound after a separate
log-equivalence proof; no such bound is assumed implicitly. -/
theorem sandwich_of_log_equivalence (H : SimpleGraph Z) (G : SimpleGraph Y)
    (F : SimpleGraph X) (he : Embeds H G) (hgf : Embeds G F)
    (hedge : ∃x y,H.Adj x y)
    (hbase : Tendsto (fun n=>B H (n+1)/A H (n+1)) atTop (𝓝 1))
    (hscale : Tendsto (fun n=>A H (n+1)/A F (n+1)) atTop (𝓝 1)) :
    Tendsto (fun n=>B G (n+1)/A G (n+1)) atTop (𝓝 1) := by
  have hW_H (n : ℕ) : 2≤W H n := W_ge_two_of_edge H hedge n
  have hW_G (n : ℕ) : 2≤W G n := (hW_H n).trans (copy_numbers G H he n).2
  have hR_H (n : ℕ) : 2≤R H n := (hW_H n).trans (W_le_R H n)
  have hR_G (n : ℕ) : 2≤R G n := (hW_G n).trans (W_le_R G n)
  have hR_F (n : ℕ) : 2≤R F n := (hR_G n).trans (copy_numbers F G hgf n).1
  have hAH (n : ℕ) : 0<A H n := Real.log_pos (by exact_mod_cast (show 1<R H n by have h:=hR_H n;omega))
  have hAG (n : ℕ) : 0<A G n := Real.log_pos (by exact_mod_cast (show 1<R G n by have h:=hR_G n;omega))
  have hAF (n : ℕ) : 0<A F n := Real.log_pos (by exact_mod_cast (show 1<R F n by have h:=hR_F n;omega))
  have hBH (n : ℕ) : 0≤B H n := Real.log_nonneg (by exact_mod_cast (show 1≤W H n by have h:=hW_H n;omega))
  have hBG (n : ℕ) : B H n≤B G n := by
    apply Real.log_le_log
    · exact_mod_cast (show 0<W H n by have h:=hW_H n;omega)
    · exact_mod_cast (copy_numbers G H he n).2
  have hA (n : ℕ) : A G n≤A F n := by
    apply Real.log_le_log
    · exact_mod_cast (show 0<R G n by have h:=hR_G n;omega)
    · exact_mod_cast (copy_numbers F G hgf n).1
  have hB (n : ℕ) : B G n≤A G n := by
    apply Real.log_le_log
    · exact_mod_cast (show 0<W G n by have h:=hW_G n;omega)
    · exact_mod_cast W_le_R G n
  have hlo (n : ℕ) : (B H (n+1)/A H (n+1))*(A H (n+1)/A F (n+1))≤
      B G (n+1)/A G (n+1) := by
    calc
      _ = B H (n+1)/A F (n+1) := by
        field_simp [ne_of_gt (hAH (n+1)),ne_of_gt (hAF (n+1))]
      _ ≤ B H (n+1)/A G (n+1) :=
        div_le_div_of_nonneg_left (hBH (n+1)) (hAG (n+1)) (hA (n+1))
      _ ≤ _ := div_le_div_of_nonneg_right (hBG (n+1)) (hAG (n+1)).le
  have hl : Tendsto (fun n=>(B H (n+1)/A H (n+1))*(A H (n+1)/A F (n+1)))
      atTop (𝓝 1) := by simpa only [one_mul] using hbase.mul hscale
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds
  · exact Eventually.of_forall hlo
  · exact Eventually.of_forall (fun n=>(div_le_one (hAG (n+1))).mpr (hB (n+1)))

#print axioms sandwich_pointwise
#print axioms amalgam_subgraph_pointwise
#print axioms leaf_subgraph_pointwise
#print axioms sandwich_of_log_equivalence
end
end WildRamseySandwich
