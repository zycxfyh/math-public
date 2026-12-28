/-
SPDX-License-Identifier: Apache-2.0
A disjoint count at one root. In addition to children of neighbours of
the vertex to insert, reserve one distinct missed child per untouched branch.
-/
import MathResearch.Transfer

namespace LocalTransfer
open Finset OreTree OreTree.Tr
open OreTree.Mx (C0)

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S U : Finset V} {d : V → ℕ} {p : V → V} {a y z : V}

omit [Fintype V] in
theorem child_count (hd : ∀ v ∈ U, dg p U a v = d v) (na : ¬ G.Adj a z) :
    (#{w ∈ U | w ≠ a ∧ p w ∈ U.filter (G.Adj z ·)} : ℤ)
      = (#{v ∈ U | G.Adj z v} : ℤ) - b G U d z := by
  rw [← RT.sum_kids, Nat.cast_sum, b]
  have one : (#{v ∈ U | G.Adj z v} : ℤ) = ∑ _v ∈ U.filter (G.Adj z ·), (1 : ℤ) := by simp
  rw [one, ← sum_sub_distrib]
  refine sum_congr rfl (fun v hv => ?_)
  obtain ⟨vu,zv⟩ := mem_filter.mp hv
  have va : v ≠ a := by intro e; subst v; exact na zv.symm
  have eq := hd v vu
  simp only [dg, ite_eq_right va] at eq
  omega

namespace Stuck

theorem forbid (h : Stuck G S U d)
    (r : RT G p U a) (hd : ∀ v ∈ U, dg p U a v = d v)
    (da : d a = 1) (hy : y ∉ U) (hz : z ∉ U) (zy : z ≠ y) (ya : G.Adj y a)
    (q : V) (hq : q ∈ U) (qa : q ≠ a) (aq : G.Adj a q) : ¬ G.Adj z (p q) := by
  intro zq
  have ha := r.root_mem
  have aS : a ∈ S := by by_contra e; have := h.adm.even a ha e; omega
  obtain ⟨g,rg,g1,g2⟩ := r.insertAt hq qa aq.symm hz zq
  apply h.no_ext ha da hz hy zy
  apply h.adm.fork ha aS da hz hy zy _ ya
  refine ⟨g,a,rg,fun x hx => ?_⟩
  rcases mem_insert.mp hx with e|xu
  · subst x; simp [g2]
  · have ne : x ≠ z := by intro e; subst x; exact hz xu
    simp only [g1 x xu, hd x xu, ite_eq_right ne]

theorem bound (h : Stuck G S U d) (hO : Ore G) (hr : 2 ≤ #Uᶜ)
    (minimal : ∀ e, Adm G S U e → Swing G U d e → #(C0 G U d) ≤ #(C0 G U e)) (hz : z ∉ U) :
    (#(C0 G U d) : ℤ) + 2 ≤ b G U d z := by
  obtain ⟨y,hy,hyz⟩ := exists_mem_ne (by omega : 1 < #Uᶜ) z
  have yo := mem_compl.mp hy
  obtain ⟨a,ha,da,ya⟩ := h.touches hO hr y yo
  have live : dR G U a ≠ 0 := (card_pos.mpr ⟨y,mem_filter.mpr ⟨hy,ya.symm⟩⟩).ne'
  have na : ¬ G.Adj a z := fun az => hyz (h.leaf_one ha da yo hz ya az.symm)
  obtain ⟨p,r,hd⟩ := h.adm.tree.root ha
  let N := U.filter (G.Adj a ·)
  let F := U.filter (fun w => w ≠ a ∧ p w ∈ U.filter (G.Adj z ·))
  let D := (U.erase a) \ (N ∪ F)
  have dis : Disjoint N F := by
    refine disjoint_left.mpr ?_
    intro q hq kq
    obtain ⟨uq,aq⟩ := mem_filter.mp hq
    obtain ⟨_,qa,zq⟩ := mem_filter.mp kq
    exact h.forbid r hd da yo hz hyz.symm ya q uq qa aq (mem_filter.mp zq).2
  have full : N ∪ F ⊆ U.erase a := by
    intro q hq
    rcases mem_union.mp hq with hq|hq
    · obtain ⟨uq,aq⟩ := mem_filter.mp hq
      exact mem_erase.mpr ⟨aq.ne.symm,uq⟩
    · obtain ⟨uq,qa,_⟩ := mem_filter.mp hq
      exact mem_erase.mpr ⟨qa,uq⟩
  -- The parent of each reserved child identifies the branch, with no collision.
  have sub : C0 G U d ⊆ D.image p := by
    intro c hc
    obtain ⟨q,hq,aq⟩ := missing_child h.adm minimal r hd da live hc
    obtain ⟨uq,qa,pq⟩ := mem_kids.mp hq
    refine mem_image.mpr ⟨q,mem_sdiff.mpr ⟨mem_erase.mpr ⟨qa,uq⟩,?_⟩,pq⟩
    intro he
    rcases mem_union.mp he with he|he
    · exact aq (mem_filter.mp he).2
    · have zz := (mem_filter.mp he).2.2
      rw [pq] at zz
      have pos : 0 < dR G U c := card_pos.mpr
        ⟨z,mem_filter.mpr ⟨mem_compl.mpr hz,(mem_filter.mp zz).2.symm⟩⟩
      exact pos.ne ((mem_filter.mp hc).2.2.symm)
  have cD : #(C0 G U d) ≤ #D := (card_le_card sub).trans card_image_le
  have tot : #D + (#N + #F) = #(U.erase a) := by
    rw [← card_union_of_disjoint dis]; exact card_sdiff_add_card_eq_card full
  have fo : (#F : ℤ) = (#{v ∈ U | G.Adj z v} : ℤ) - b G U d z := child_count hd na
  have ea : G.degree a = #N + dR G U a := deg_split U a
  have ez : G.degree z = #{v ∈ U | G.Adj z v} + dR G U z := deg_split U z
  have all := card_add_card_compl U
  have oa := hO a z (by intro e; subst a; exact hz ha) na
  have ea1 := h.dR_leaf ha da
  have ez1 := Mx.dR_lt (G := G) hz
  have eU := card_erase_add_one ha
  omega

/-- The strengthened lower bounds for all omitted vertices contradict the leaf count. -/
theorem smaller (h : Stuck G S U d) (hO : Ore G) (hr : 2 ≤ #Uᶜ) :
    ∃ e, Adm G S U e ∧ Swing G U d e ∧ #(C0 G U e) < #(C0 G U d) := by
  by_contra! hmin
  have many : ∑ _z ∈ Uᶜ, ((#(C0 G U d) : ℤ)+2) ≤ ∑ z ∈ Uᶜ, b G U d z :=
    sum_le_sum fun z hz => h.bound hO hr hmin (mem_compl.mp hz)
  rw [sum_const,nsmul_eq_mul] at many
  have low : (2:ℤ) * (#(C0 G U d)+2 : ℤ) ≤ (#Uᶜ : ℤ) * (#(C0 G U d)+2 : ℤ) :=
    mul_le_mul_of_nonneg_right (by omega) (by omega)
  have up := h.sum_b
  omega

end Stuck
end LocalTransfer
