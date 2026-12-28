import WildRamseySameColour
import WildRamseyLogDensity

namespace WildRamseyBlockAudit
open WildRamseyRootedStrip WildRamseyRichExtension WildRamseyOrderedBlocks WildRamseySameColour
noncomputable section

/-- Two triangles sharing vertex 2, a nontrivial two-block example. -/
def bowtie : SimpleGraph (Fin 5) where
  Adj x y := x≠y ∧ ((x.val≤2 ∧ y.val≤2) ∨ (2≤x.val ∧ 2≤y.val))
  symm := ⟨fun _ _ h=>⟨h.1.symm,h.2.elim (fun p=>Or.inl ⟨p.2,p.1⟩)
    (fun p=>Or.inr ⟨p.2,p.1⟩)⟩⟩
  loopless := ⟨fun _ h=>h.1 rfl⟩

theorem bowtie_ordered : Ordered bowtie 2 Finset.univ := by
  have hA : Ordered bowtie 2 (({0}:Finset (Fin 5))∪{1,2}) := by
    apply Ordered.attach 0 (Ordered.singleton 0)
    · decide
    · decide
    · decide
    · decide
    · intro x hx y hy h
      exact Finset.mem_singleton.mp hx
  have hAe : (({0}:Finset (Fin 5))∪{1,2})={0,1,2} := by decide
  rw [hAe] at hA
  have hB : Ordered bowtie 2 (({0,1,2}:Finset (Fin 5))∪{3,4}) := by
    apply Ordered.attach 2 hA
    · decide
    · decide
    · decide
    · decide
    · intro x hx y hy hxy
      have hxle : x.val≤2 := by
        simp only [Finset.mem_insert,Finset.mem_singleton] at hx
        rcases hx with h|h|h <;> subst x <;> decide
      have hygt : 2<y.val := by
        simp only [Finset.mem_insert,Finset.mem_singleton] at hy
        rcases hy with h|h <;> subst y <;> decide
      change x≠y ∧ ((x.val≤2 ∧ y.val≤2) ∨ (2≤x.val ∧ 2≤y.val)) at hxy
      apply Fin.ext
      rcases hxy.2 with h|h <;> omega
  have hU : (({0,1,2}:Finset (Fin 5))∪{3,4})=Finset.univ := by decide
  simpa only [hU] using hB

/-- Wrong root/cross-edge premises are genuinely rejected: the complete
    five-point graph has a forbidden cross-edge (0,3) in this partition. -/
theorem cross_guard_fails :
    ¬(∀ x∈({0,1,2}:Finset (Fin 5)),∀ y∈({3,4}:Finset (Fin 5)),
      (⊤:SimpleGraph (Fin 5)).Adj x y → x=2) := by
  intro h
  have hh := h 0 (by decide) 3 (by decide) ((SimpleGraph.top_adj 0 3).mpr (by decide))
  exact (by decide : (0:Fin 5)≠2) hh

/-- The theorem can be applied to a concrete graph rather than relying
    on an empty or fabricated ordered class. This is a threshold
    implication for arbitrary k and positive actual triangle threshold r. -/
theorem bowtie_same_colour (k r : ℕ) (hr:0<r)
    (hR : RamseyAt (SimpleGraph.completeGraph (Fin 3)) k r) :
    RamseyAt bowtie k ((16*k+1)*(r-1)+1) := by
  have h := same_colour_transfer bowtie 2 k r (by decide) hr bowtie_ordered hR
  simpa [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using h

#check WildRamseyRootedStrip.strip
#check WildRamseyRichExtension.fresh_block
#check WildRamseyOrderedBlocks.sparse_delete_ordered
#check WildRamseySameColour.same_colour_transfer
#check bowtie_same_colour
#print axioms WildRamseyRootedStrip.strip
#print axioms WildRamseyRootedStrip.poor_step
#print axioms WildRamseyRichExtension.neighbor_supported
#print axioms WildRamseyRichExtension.fresh_block
#print axioms WildRamseyRichExtension.triangle_supported
#print axioms WildRamseyRichExtension.zero_width_guard_fails
#print axioms WildRamseyOrderedBlocks.partial_embedding
#print axioms WildRamseyOrderedBlocks.sparse_delete_ordered
#print axioms WildRamseySameColour.complete_embeds_support
#print axioms WildRamseySameColour.same_colour_transfer
#print axioms WildRamseyLogDensity.bad_count_log_bound
#print axioms bowtie_ordered
#print axioms cross_guard_fails
#print axioms bowtie_same_colour
end
end WildRamseyBlockAudit
