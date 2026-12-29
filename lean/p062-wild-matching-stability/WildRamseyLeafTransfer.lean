import WildRamseyLeafAttachment
import WildRamseyRecurrenceLimit

namespace WildRamseyLeafTransfer
open Classical WildRamseyOrderedBlocks WildRamseyRootedStrip WildRamseySparse
open WildRamseySameColour WildRamseyMaximumBridge WildRamseyOriginalDensity
open WildRamseyLeafAttachment
noncomputable section
variable {Y Z : Type*} [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]

/-- The same sparse-edge-deletion/independent-subset proof used for Ordered
blocks works for any two targets. Ordinary colours are never multiplied.
This isolates the genuinely shared final transfer. -/
theorem transfer_from_deletion (G : SimpleGraph Y) (H : SimpleGraph Z)
    (k r b : ℕ) (hr : 0<r)
    (hD : ∀ F : SimpleGraph (Fin ((2*(k*b)+1)*(r-1)+1)), ¬Embeds G F →
      ∃ out : Fin ((2*(k*b)+1)*(r-1)+1)→Finset (Fin ((2*(k*b)+1)*(r-1)+1)),
        (∀x,(out x).card≤b) ∧ ¬Embeds H (survive F out))
    (hRamsey : RamseyAt H k r) :
    RamseyAt G k ((2*(k*b)+1)*(r-1)+1) := by
  intro c hc
  by_contra hn
  push_neg at hn
  let n := (2*(k*b)+1)*(r-1)+1
  have hd (i : Fin k) :
      ∃ out : Fin n→Finset (Fin n),(∀x,(out x).card≤b) ∧
        ¬Embeds H (survive (colourGraph c hc i) out) :=
    hD (colourGraph c hc i) (hn i)
  let out (i : Fin k) := Classical.choose (hd i)
  have hb (i : Fin k) : ∀x,(out i x).card≤b := (Classical.choose_spec (hd i)).1
  have hfree (i : Fin k) : ¬Embeds H (survive (colourGraph c hc i) (out i)) :=
    (Classical.choose_spec (hd i)).2
  let U (x : Fin n) : Finset (Fin n) := Finset.univ.biUnion (fun i : Fin k=>out i x)
  have hU (x : Fin n) : (U x).card≤k*b := by
    calc
      (U x).card ≤ ∑ i : Fin k,(out i x).card := Finset.card_biUnion_le
      _ ≤ ∑ _i : Fin k,b := Finset.sum_le_sum (fun i _=>hb i x)
      _ = k*b := by simp
  obtain ⟨T,_,hT,hind⟩ := sparse_independent U (k*b) hU Finset.univ
  have hineq : n≤(2*(k*b)+1)*T.card := by simpa using hT
  have hrT : r≤T.card := by
    by_contra h
    have hle : T.card≤r-1 := by omega
    have hh := Nat.mul_le_mul_left (2*(k*b)+1) hle
    have hnot := hineq.trans hh
    change (2*(k*b)+1)*(r-1)+1≤(2*(k*b)+1)*(r-1) at hnot
    omega
  obtain ⟨S,hST,hSc⟩ : ∃ S⊆T,S.card=r := Finset.exists_subset_card_eq hrT
  have heq : Fintype.card (Fin r)=Fintype.card {x : Fin n // x∈S} := by simp [hSc]
  let e := Fintype.equivOfCardEq heq
  let f (x : Fin r) : Fin n := (e x).val
  have hfi : Function.Injective f := fun x y h=>e.injective (Subtype.ext h)
  have hfT (x : Fin r) : f x∈T := hST (e x).property
  let c' (x y : Fin r) := c (f x) (f y)
  have hc' (x y : Fin r) : c' x y=c' y x := hc (f x) (f y)
  obtain ⟨i,g,hgi,hga⟩ := hRamsey c' hc'
  apply hfree i
  refine ⟨f∘g,hfi.comp hgi,?_⟩
  intro x y hxy
  have h := hga x y hxy
  have hne : f (g x)≠f (g y) := fun hh=>h.1 (hfi hh)
  have hno := hind _ (hfT (g x)) _ (hfT (g y)) hne
  refine ⟨⟨hne,h.2⟩,?_,?_⟩
  · intro hh
    exact hno ⟨hne,Or.inl (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hh⟩)⟩
  · intro hh
    exact hno ⟨hne,Or.inr (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hh⟩)⟩

theorem same_colour_leaf (G : SimpleGraph Y) (C : Finset Y)
    (hC : C.Nonempty) (hsize : 2≤Fintype.card Y)
    (hnoIso : ∀ x : (C : Set Y),∃y : (C : Set Y),(G.induce (C : Set Y)).Adj x y)
    (horder : LeafTail G C Finset.univ) (k r : ℕ) (hr : 0<r)
    (hramsey : RamseyAt (G.induce (C : Set Y)) k r) :
    RamseyAt G k ((2*(k*(Fintype.card Y-2))+1)*(r-1)+1) :=
  transfer_from_deletion G (G.induce (C : Set Y)) k r (Fintype.card Y-2)
    hr (fun F hfree=>sparse_leaf G F C hC hsize hnoIso horder hfree) hramsey

/-- Copy monotonicity for the actual least ordinary and wild thresholds.
Neither least-threshold comparison assumes monotonicity in host order. -/
theorem copy_numbers (G : SimpleGraph Y) (H : SimpleGraph Z)
    (he : Embeds H G) (n : ℕ) : R H n≤R G n ∧ W H n≤W G n := by
  constructor
  · apply (R_least H n).2
    intro c hc
    obtain ⟨i,g,hgi,hga⟩ := (R_least G n).1 c hc
    obtain ⟨f,hfi,hfa⟩ := he
    exact ⟨i,g∘f,hgi.comp hfi,fun x y h=>hga _ _ (hfa x y h)⟩
  · exact (W_least H n).2 (wild_mono_copy H G he (n+1) (W G n) (W_least G n).1)

theorem seed_embeds (G : SimpleGraph Y) (C : Finset Y) :
    Embeds (G.induce (C : Set Y)) G :=
  ⟨Subtype.val,Subtype.val_injective,fun _ _ h=>h⟩

/-- Same-k sharp polynomial comparison for a general seed; the factor is
linear in k and fixed target order, not a change to the palette. -/
theorem leaf_R_bound (G : SimpleGraph Y) (C : Finset Y)
    (hC : C.Nonempty) (hsize : 2≤Fintype.card Y)
    (hnoIso : ∀ x : (C : Set Y),∃y : (C : Set Y),(G.induce (C : Set Y)).Adj x y)
    (horder : LeafTail G C Finset.univ) (n : ℕ) :
    R (G.induce (C : Set Y)) n≤R G n ∧
      R G n≤(2*((n+1)*(Fintype.card Y-2))+1)*(R (G.induce (C : Set Y)) n-1)+1 := by
  haveI : Nonempty (C : Set Y) := ⟨⟨Classical.choose hC,Classical.choose_spec hC⟩⟩
  have hr := WildRamseyThreshold.ramsey_positive (G.induce (C : Set Y)) (n+1)
    (R (G.induce (C : Set Y)) n) (by omega) (R_least _ n).1
  exact ⟨(copy_numbers G _ (seed_embeds G C) n).1,
    (R_least G n).2 (same_colour_leaf G C hC hsize hnoIso horder (n+1) _
      hr (R_least _ n).1)⟩

#print axioms transfer_from_deletion
#print axioms same_colour_leaf
#print axioms copy_numbers
#print axioms seed_embeds
#print axioms leaf_R_bound
end
end WildRamseyLeafTransfer
