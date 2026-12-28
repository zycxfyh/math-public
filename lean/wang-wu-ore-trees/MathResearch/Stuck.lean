/-
SPDX-License-Identifier: Apache-2.0
Adapted from Zackary Loevseth's prescribed-odd-vertices-lean, commit
f22bd4e2e50ad8d8960b8489687caab82c13e7f5, OreTree/Complete.lean
and OreTree/Finish.lean. Original license in LICENSE.upstream.
Changes: replace Mx and Low by a local ban on turning one leaf into a branch while adding two leaves,
expose the leaf-neighbour lemma and separate parity from any extremality.
The remaining transfer and progress arguments are in separate modules.
-/
import OreTree.Main

set_option linter.unusedSectionVars false
namespace LocalTransfer
open Finset OreTree OreTree.Tr

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S U : Finset V} {d : V → ℕ}

/-- Degree effect of promoting one old leaf and adding two new leaves. -/
def forkDegree (d : V → ℕ) (a y z : V) (x : V) : ℕ :=
  if x = z then 1 else if x = y then 1 else d x + if x = a then 2 else 0

/-- No admissible tree with one fork-degree update. All other old degrees stay fixed. -/
structure Stuck (G : SimpleGraph V) [DecidableRel G.Adj] (S U : Finset V) (d : V → ℕ) : Prop where
  adm : Adm G S U d
  no_ext : ∀ {a y z : V}, a ∈ U → d a = 1 → y ∉ U → z ∉ U → y ≠ z →
    Adm G S (insert z (insert y U)) (forkDegree d a y z) → False

namespace Stuck
open OreTree.Mx (C0 dR_lt b_nonpos)
theorem mem_S (h : Stuck G S U d) {y : V} (hy : y ∉ U) : y ∈ S := by
  by_contra e; exact hy (h.adm.cover y e)

/-- A leaf has at most one omitted neighbour. -/
theorem leaf_one (h : Stuck G S U d) {a y z : V} (ha : a ∈ U) (d1 : d a = 1) (hy : y ∉ U) (hz : z ∉ U)
    (ay : G.Adj y a) (az : G.Adj z a) : y = z := by
  by_contra hyz
  have haS : a ∈ S := by by_contra e; have := h.adm.even a ha e; omega
  exact h.no_ext ha d1 hy hz hyz (h.adm.fork ha haS d1 hy hz hyz (h.adm.tree.leaf ha hy ay) az)

theorem dR_leaf (h : Stuck G S U d) {a : V} (ha : a ∈ U) (d1 : d a = 1) : dR G U a ≤ 1 := by
  refine card_le_one.2 fun y hy z hz => ?_
  simp only [mem_filter, mem_compl] at hy hz
  exact h.leaf_one ha d1 hy.1 hz.1 hy.2.symm hz.2.symm

/-- First half of (6). -/
theorem b_ge' (hO : Ore G) (h : Stuck G S U d) {a y z : V} (hy : y ∉ U) (hz : z ∉ U) (hyz : y ≠ z) (ha : a ∈ U)
    (d1 : d a = 1) (az : G.Adj z a) : (#Uᶜ : ℤ) + 1 - dR G U y ≤ b G U d y := by
  by_contra hc
  have haS : a ∈ S := by by_contra e; have := h.adm.even a ha e; omega
  have h1 := h.dR_leaf ha d1
  have h2 := h.adm.tree.insertion ha hy (hO a y fun e => hy (e ▸ ha)) (Or.inr (by omega))
  exact h.no_ext ha d1 hy hz hyz (h.adm.fork ha haS d1 hy hz hyz h2 az)

theorem exists_leaf (h : Stuck G S U d) : ∃ a ∈ U, d a = 1 := by
  by_contra hn
  push Not at hn
  have h1 := h.adm.tree.sum
  have h2 : ∑ v ∈ U, 2 ≤ ∑ v ∈ U, d v := sum_le_sum fun v hv => by
    have := h.adm.tree.pos h.adm.two hv
    have := hn v hv
    omega
  rw [sum_const, smul_eq_mul] at h2
  omega


/-- An omitted vertex has a neighbour among the current leaves. -/
theorem touches (hO : Ore G) (h : Stuck G S U d) (hr : 2 ≤ #Uᶜ) :
    ∀ y, y ∉ U → ∃ a ∈ U, d a = 1 ∧ G.Adj y a := by
  intro y hy
  by_contra hn
  push Not at hn
  have b0 := b_nonpos h.adm.tree h.adm.two hn
  have dy := dR_lt (G := G) hy
  have none : ∀ a ∈ U, d a = 1 → ∀ z, z ∉ U → ¬ G.Adj z a := by
    intro a ha d1 z hz az
    by_cases e : y = z
    · exact hn a ha d1 (e ▸ az)
    · have := b_ge' hO h hy hz e ha d1 az
      omega
  obtain ⟨a, ha, d1⟩ := h.exists_leaf
  have haS : a ∈ S := by by_contra e; have := h.adm.even a ha e; omega
  obtain ⟨z, hz, hzy⟩ := exists_mem_ne (by omega : 1 < #Uᶜ) y
  have hz := mem_compl.1 hz
  have d0 : dR G U a = 0 := card_eq_zero.2 (filter_eq_empty_iff.2 fun v hv av =>
    none a ha d1 v (mem_compl.1 hv) av.symm)
  have ay : a ≠ y := fun e => hy (e ▸ ha)
  have t1 := h.adm.tree.insertion ha hy (hO a y ay) (Or.inr (by omega))
  have hz' : z ∉ insert y U := by simp [hzy, hz]
  have c1 : #(insert y U)ᶜ + 1 = #Uᶜ := by
    rw [compl_insert]; exact card_erase_add_one (mem_compl.2 hy)
  have d2 : dR G (insert y U) a = 0 := by
    refine card_eq_zero.2 (filter_eq_empty_iff.2 fun v hv av => ?_)
    simp only [mem_compl, mem_insert, not_or] at hv
    exact none a ha d1 v hv.2 av.symm
  have d3 := dR_lt (G := G) hz'
  have b1 : b G (insert y U) (fun x => if x = y then 1 else d x + if x = a then 1 else 0) z ≤ 1 := by
    rw [b, filter_insert]
    have rest : ∑ v ∈ U with G.Adj z v, (2 - (((if v = y then 1 else d v + if v = a then 1 else 0 : ℕ)) : ℤ)) ≤ 0 := by
      refine sum_nonpos fun v hv => ?_
      obtain ⟨hv, av⟩ := mem_filter.1 hv
      have h1 := h.adm.tree.pos h.adm.two hv
      have h2 : d v ≠ 1 := fun e => none v hv e z hz av
      have h3 : v ≠ y := fun e => hy (e ▸ hv)
      rw [ite_eq_right h3]; push_cast; split_ifs <;> omega
    split_ifs
    · rw [sum_insert (by simp [hy])]; simp only [ite_true]; push_cast at rest ⊢; linarith
    · linarith
  have t2 := t1.insertion (mem_insert_of_mem ha) hz' (hO a z fun e => hz (e ▸ ha)) (Or.inr (by omega))
  have yS := h.mem_S hy
  have zS := h.mem_S hz
  have eq :
      (fun x => if x = z then 1 else
        (if x = y then 1 else d x + if x = a then 1 else 0) + if x = a then 1 else 0)
        = forkDegree d a y z := by
    funext x
    by_cases hx : x = a
    · subst x
      have az : a ≠ z := fun e => hz (e ▸ ha)
      simp [forkDegree, ay, az]
    · simp [forkDegree, hx]
  rw [eq] at t2
  refine h.no_ext ha d1 hy hz hzy.symm ⟨t2, fun v hv => by simp [h.adm.cover v hv], fun v hv hS => ?_, fun v hv hS => ?_, ?_⟩
  · by_cases e1 : v = z
    · simp [forkDegree, e1]
    by_cases e2 : v = y
    · simp [forkDegree, e2, hzy.symm]
    by_cases e3 : v = a
    · subst e3; simp [forkDegree, e1, e2, d1]
    · have hv : v ∈ U := by simpa [forkDegree, e1, e2] using hv
      simpa [forkDegree, e1, e2, e3] using h.adm.odd v hv hS
  · have e1 : v ≠ z := fun e => hS (e ▸ zS)
    have e2 : v ≠ y := fun e => hS (e ▸ yS)
    have e3 : v ≠ a := fun e => hS (e ▸ haS)
    simpa [forkDegree, e1, e2, e3] using h.adm.even v (h.adm.cover v hS) hS
  · exact h.adm.two.trans (card_le_card fun x hx => by simp [hx])

/-- (7). -/
theorem sum_b (h : Stuck G S U d) : ∑ y ∈ Uᶜ, b G U d y ≤ 2 + #(C0 G U d) := by
  have e1 : ∑ y ∈ Uᶜ, b G U d y = ∑ v ∈ U, (2 - (d v : ℤ)) * dR G U v := by
    simp only [b, sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun v _ => ?_
    rw [dR, card_filter, Nat.cast_sum, mul_sum]
    refine sum_congr rfl fun y _ => ?_
    simp only [G.adj_comm y v]
    split_ifs <;> simp
  have e2 : (#(C0 G U d) : ℤ) = ∑ v ∈ U, if d v = 3 ∧ dR G U v = 0 then 1 else 0 := by
    rw [C0, card_filter]; push_cast; rfl
  have e3 : ∑ v ∈ U, (2 - (d v : ℤ)) = 2 := by
    have := h.adm.tree.sum
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
    have : ((∑ v ∈ U, d v : ℕ) : ℤ) + 2 = 2 * #U := by exact_mod_cast this
    push_cast at this; linarith
  rw [e1, e2]
  refine le_trans ?_ (add_le_add_left (le_of_eq e3) _)
  rw [← sum_add_distrib]
  refine sum_le_sum fun v hv => ?_
  by_cases hS : v ∈ S
  · rcases h.adm.odd v hv hS with e | e
    · have := h.dR_leaf hv e
      simp only [e]; norm_num; omega
    · simp only [e]; norm_num
      split_ifs <;> omega
  · rw [h.adm.even v hv hS]; norm_num


theorem two_missing (h : Stuck G S U d) (hS : Even #S) (hU : U ≠ univ) : 2 ≤ #Uᶜ := by
  have r1 : 0 < #Uᶜ := card_pos.2 (by
    rw [← ne_empty_iff_nonempty]; intro e; exact hU (by simpa using congrArg compl e))
  have ev : Even (∑ v ∈ U, (d v + if v ∈ S then 1 else 0)) := by
    refine sum_induction _ Even (fun _ _ => Even.add) (by simp) fun v hv => ?_
    by_cases hvS : v ∈ S
    · rcases h.adm.odd v hv hvS with e | e <;> simp only [e, hvS, ite_true] <;> decide
    · simp [h.adm.even v hv hvS, hvS]
  have c1 : ∑ v ∈ U, (if v ∈ S then 1 else 0) = #(U ∩ S) := by
    rw [← card_filter]; congr 1
  have c2 : #(U ∩ S) + #Uᶜ = #S := by
    have : Uᶜ = S \ U := by
      ext v; simp only [mem_compl, mem_sdiff]
      exact ⟨fun hv => ⟨h.mem_S hv, hv⟩, fun hv => hv.2⟩
    rw [this, inter_comm]; exact card_inter_add_card_sdiff S U
  have c3 := h.adm.tree.sum
  rw [sum_add_distrib, c1] at ev
  show 2 ≤ #Uᶜ
  exact by
    obtain ⟨a, ha⟩ := ev
    obtain ⟨b, hb⟩ := hS
    omega

end Stuck
end LocalTransfer
