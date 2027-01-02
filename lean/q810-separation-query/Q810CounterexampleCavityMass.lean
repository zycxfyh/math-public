import Q810CounterexampleCavityPaths
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace Q810.Counterexample
open Finset
open scoped BigOperators

theorem nodes_sum_succ (a : Arc) (h : ℕ) (f : List BaseV → ℚ) :
    (∑ p ∈ nodes (h+1) a, f p) =
      f [] + ∑ b ∈ children a, ∑ q ∈ nodes h b, f (b.val.1 :: q) := by
  have hn : [] ∉ (children a).biUnion
      (fun b => (nodes h b).image (List.cons b.val.1)) := by
    intro hm
    obtain ⟨b,hb,hm'⟩ := Finset.mem_biUnion.mp hm
    obtain ⟨q,hq,he⟩ := Finset.mem_image.mp hm'
    cases he
  have hd : Set.PairwiseDisjoint (↑(children a) : Set Arc)
      (fun b => (nodes h b).image (List.cons b.val.1)) := by
    intro b hb c hc hne
    apply Finset.disjoint_left.mpr
    intro p hp hpc
    obtain ⟨q,hq,he⟩ := Finset.mem_image.mp hp
    obtain ⟨r,hr,he'⟩ := Finset.mem_image.mp hpc
    have heq := (List.cons.inj (he.trans he'.symm)).1
    exact hne (child_first_injective a hb hc heq)
  rw [nodes,Finset.sum_insert hn,Finset.sum_biUnion hd]
  congr 1
  apply Finset.sum_congr rfl
  intro b hb
  rw [Finset.sum_image]
  intro x hx y hy he
  exact (List.cons.inj he).2

noncomputable def frontierMass (h : ℕ) (a : Arc) : ℚ :=
  ∑ p ∈ (nodes h a).filter (fun p => p.length = h), (1/2 : ℚ)^p.length

def decay : ℚ := 50 / 51

theorem pathMass_zero (a : Arc) : pathMass 0 a = 1 := by
  simp [pathMass,nodes]

theorem pathMass_succ (a : Arc) (h : ℕ) :
    pathMass (h+1) a = 1 + (1/2 : ℚ) * (∑ b ∈ children a, pathMass h b) := by
  change (∑ p ∈ nodes (h+1) a, (1/2 : ℚ)^p.length) = _
  rw [nodes_sum_succ]
  simp only [List.length_nil,pow_zero]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b hb
  rw [pathMass,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q hq
  simp [pow_succ,mul_comm]

theorem frontierMass_eq_sum (a : Arc) (h : ℕ) :
    frontierMass h a =
      ∑ p ∈ nodes h a, if p.length = h then (1/2 : ℚ)^p.length else 0 := by
  simp only [frontierMass,Finset.sum_filter]

theorem frontierMass_zero (a : Arc) : frontierMass 0 a = 1 := by
  change (∑ p ∈ ({[]} : Finset (List BaseV)).filter (fun p => p.length = 0),
    (1/2 : ℚ)^p.length) = 1
  have he : ({[]} : Finset (List BaseV)).filter (fun p => p.length = 0) = {[]} := by
    ext p
    simp
  rw [he]
  simp

theorem frontierMass_succ (a : Arc) (h : ℕ) :
    frontierMass (h+1) a = (1/2 : ℚ) * (∑ b ∈ children a, frontierMass h b) := by
  rw [frontierMass_eq_sum,nodes_sum_succ]
  simp only [List.length_nil,Nat.zero_ne_add_one,if_false,zero_add]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b hb
  rw [frontierMass_eq_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q hq
  by_cases he : q.length = h <;> simp [he,pow_succ,mul_comm]

theorem decay_nonneg : 0 ≤ decay := by norm_num [decay]

theorem decay_step (a : Arc) :
    (1/2 : ℚ) * (∑ b ∈ children a, cavityA b) ≤ decay * cavityA a := by
  have h := (A_bounds a).2
  have hr := A_recurrence a
  unfold decay
  linarith

theorem pathMass_nonneg (a : Arc) (h : ℕ) : 0 ≤ pathMass h a := by
  unfold pathMass
  exact Finset.sum_nonneg fun p _ => pow_nonneg (by norm_num) _

theorem pathMass_deficit (a : Arc) (h : ℕ) :
    0 ≤ cavityA a - pathMass h a ∧
      cavityA a - pathMass h a ≤ decay^(h+1) * cavityA a := by
  induction h generalizing a with
  | zero =>
    rw [pathMass_zero]
    have ha := A_bounds a
    simp only [Nat.zero_add,pow_one]
    unfold decay
    constructor <;> linarith
  | succ h ih =>
    have hd : cavityA a - pathMass (h+1) a =
        (1/2 : ℚ) * (∑ b ∈ children a, (cavityA b - pathMass h b)) := by
      rw [A_recurrence a,pathMass_succ,Finset.sum_sub_distrib]
      ring
    rw [hd]
    constructor
    · exact mul_nonneg (by norm_num)
        (Finset.sum_nonneg fun b _ => (ih b).1)
    · calc
        _ ≤ (1/2 : ℚ) * (∑ b ∈ children a, decay^(h+1)*cavityA b) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b _ => (ih b).2) (by norm_num)
        _ = decay^(h+1) * ((1/2 : ℚ) * (∑ b ∈ children a, cavityA b)) := by
          rw [← Finset.mul_sum]
          ring
        _ ≤ decay^(h+1) * (decay * cavityA a) :=
          mul_le_mul_of_nonneg_left (decay_step a) (pow_nonneg decay_nonneg _)
        _ = decay^(h+1+1) * cavityA a := by rw [pow_succ]; ring

theorem pathMass_le (a : Arc) (h : ℕ) : pathMass h a ≤ cavityA a :=
  sub_nonneg.mp (pathMass_deficit a h).1

theorem frontierMass_le (a : Arc) (h : ℕ) :
    frontierMass h a ≤ decay^h * cavityA a := by
  induction h generalizing a with
  | zero =>
    rw [frontierMass_zero,pow_zero,one_mul]
    linarith [(A_bounds a).1]
  | succ h ih =>
    rw [frontierMass_succ]
    calc
      _ ≤ (1/2 : ℚ) * (∑ b ∈ children a, decay^h*cavityA b) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b _ => ih b) (by norm_num)
      _ = decay^h * ((1/2 : ℚ) * (∑ b ∈ children a, cavityA b)) := by
        rw [← Finset.mul_sum]
        ring
      _ ≤ decay^h * (decay * cavityA a) :=
        mul_le_mul_of_nonneg_left (decay_step a) (pow_nonneg decay_nonneg _)
      _ = decay^(h+1) * cavityA a := by rw [pow_succ]; ring

end Q810.Counterexample
