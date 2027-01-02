import Q810CounterexampleCoreCount
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace Q810.Counterexample
open SimpleGraph Finset
open scoped BigOperators

/-- Fully explicit retained paths, length zero through three. This is
complete on the four core vertices, independently of graph decidability. -/
def coreConnA (A : Fin 4 → Fin 4 → Prop) (T : Finset (Fin 4)) (i j : Fin 4) : Prop :=
  i∈T ∧ j∈T ∧ (i=j ∨ A i j ∨
    (∃ k : Fin 4, k∈T ∧ A i k ∧ A k j) ∨
    (∃ k l : Fin 4, k∈T ∧ l∈T ∧ A i k ∧ A k l ∧ A l j))

instance (A : Fin 4 → Fin 4 → Prop) [DecidableRel A]
    (T : Finset (Fin 4)) (i j : Fin 4) : Decidable (coreConnA A T i j) :=
  inferInstanceAs (Decidable (i∈T ∧ j∈T ∧ (i=j ∨ A i j ∨
    (∃ k : Fin 4, k∈T ∧ A i k ∧ A k j) ∨
    (∃ k l : Fin 4, k∈T ∧ l∈T ∧ A i k ∧ A k l ∧ A l j))))

theorem shortCoreWalk (Q : SimpleGraph (Fin 4)) (T : Finset (Fin 4))
    {a b : (T:Set (Fin 4))} (p : (Q.induce (T:Set (Fin 4))).Walk a b)
    (h : p.length<4) :
    a.val=b.val ∨ Q.Adj a.val b.val ∨
      (∃ k : Fin 4, k∈T ∧ Q.Adj a.val k ∧ Q.Adj k b.val) ∨
      (∃ k l : Fin 4, k∈T ∧ l∈T ∧ Q.Adj a.val k ∧ Q.Adj k l ∧ Q.Adj l b.val) := by
  cases p with
  | nil => exact Or.inl rfl
  | @cons a c b hac p =>
    cases p with
    | nil => exact Or.inr (Or.inl hac)
    | @cons c d b hcd p =>
      cases p with
      | nil => exact Or.inr (Or.inr (Or.inl ⟨c.val,c.property,hac,hcd⟩))
      | @cons d e b hde p =>
        cases p with
        | nil => exact Or.inr (Or.inr (Or.inr ⟨c.val,d.val,c.property,d.property,hac,hcd,hde⟩))
        | cons h' p =>
          simp at h
          omega

theorem coreConn_iff (Q : SimpleGraph (Fin 4)) (T : Finset (Fin 4)) (i j : Fin 4) :
    coreConnA Q.Adj T i j ↔ sameComp Q T i j := by
  constructor
  · rintro ⟨hi,hj,h|h|⟨k,hk,hik,hkj⟩|⟨k,l,hk,hl,hik,hkl,hlj⟩⟩
    · subst j
      exact attachRel_refl hi
    · exact attachRel_edge hi hj h
    · exact attachRel_trans (attachRel_edge hi hk hik) (attachRel_edge hk hj hkj)
    · exact attachRel_trans (attachRel_edge hi hk hik)
        (attachRel_trans (attachRel_edge hk hl hkl) (attachRel_edge hl hj hlj))
  · rintro ⟨hi,hj,hr⟩
    refine ⟨hi,hj,?_⟩
    refine hr.elim_path fun p=>?_
    have hc : Fintype.card (T:Set (Fin 4)) ≤ 4 := by
      simpa using Fintype.card_le_of_injective (fun x : (T:Set (Fin 4))=>x.val) Subtype.val_injective
    have hp : p.val.length < Fintype.card (T:Set (Fin 4)) := p.isPath.length_lt
    exact shortCoreWalk Q T p.val (lt_of_lt_of_le hp hc)

def edgeRel (s t a b : Fin 4) : Prop :=
  (a=s ∧ b=t ∨ a=t ∧ b=s) ∧ a≠b

instance (s t a b : Fin 4) : Decidable (edgeRel s t a b) :=
  inferInstanceAs (Decidable ((a=s ∧ b=t ∨ a=t ∧ b=s) ∧ a≠b))

def coreAdjG (a b : Fin 4) : Prop := (edgeRel 0 1 a b ∨ edgeRel 1 2 a b) ∨ edgeRel 2 3 a b
def coreAdjH (a b : Fin 4) : Prop := (edgeRel 0 2 a b ∨ edgeRel 2 1 a b) ∨ edgeRel 1 3 a b
def coreAdjToggle (i j a b : Fin 4) : Prop :=
  (coreAdjG a b ∧ ¬edgeRel i j a b) ∨ (edgeRel i j a b ∧ ¬coreAdjG a b)

instance : DecidableRel coreAdjG := fun a b =>
  inferInstanceAs (Decidable ((edgeRel 0 1 a b ∨ edgeRel 1 2 a b) ∨ edgeRel 2 3 a b))
instance : DecidableRel coreAdjH := fun a b =>
  inferInstanceAs (Decidable ((edgeRel 0 2 a b ∨ edgeRel 2 1 a b) ∨ edgeRel 1 3 a b))
instance (i j : Fin 4) : DecidableRel (coreAdjToggle i j) := fun a b =>
  inferInstanceAs (Decidable ((coreAdjG a b ∧ ¬edgeRel i j a b) ∨
    (edgeRel i j a b ∧ ¬coreAdjG a b)))

theorem coreAdjG_iff (a b : Fin 4) : pathCoreG.Adj a b ↔ coreAdjG a b := by
  simp [pathCoreG,coreAdjG,edgeRel,SimpleGraph.sup_adj,SimpleGraph.edge_adj]
theorem coreAdjH_iff (a b : Fin 4) : pathCoreH.Adj a b ↔ coreAdjH a b := by
  simp [pathCoreH,coreAdjH,edgeRel,SimpleGraph.sup_adj,SimpleGraph.edge_adj]
theorem coreAdjToggle_iff (i j a b : Fin 4) : (pathCoreToggle i j).Adj a b ↔ coreAdjToggle i j a b := by
  simp [pathCoreToggle,coreAdjToggle,coreAdjG_iff,edgeRel,SimpleGraph.sup_adj,
    SimpleGraph.sdiff_adj,SimpleGraph.edge_adj]

noncomputable def coreCoeff (Q L : SimpleGraph (Fin 4)) (p : Fin 4 × Fin 4) : ℕ := by
  classical
  exact ((Finset.univ : Finset (Fin 4)).powerset.filter
    (fun T=>p∈coreBadPairs Q L T)).card

def coreCoeffDec (A B : Fin 4 → Fin 4 → Prop) [DecidableRel A] [DecidableRel B]
    (p : Fin 4 × Fin 4) : ℕ :=
  ((Finset.univ : Finset (Fin 4)).powerset.filter
    (fun T=>p.1<p.2 ∧ ¬(coreConnA A T p.1 p.2 ↔ coreConnA B T p.1 p.2))).card

theorem coreCoeff_eq_dec (Q L : SimpleGraph (Fin 4))
    (A B : Fin 4 → Fin 4 → Prop) [DecidableRel A] [DecidableRel B]
    (hA : ∀ a b, Q.Adj a b ↔ A a b) (hB : ∀ a b, L.Adj a b ↔ B a b)
    (p : Fin 4 × Fin 4) : coreCoeff Q L p = coreCoeffDec A B p := by
  classical
  unfold coreCoeff coreCoeffDec
  congr 1
  ext T
  simp only [Finset.mem_filter,mem_coreBadPairs,←coreConn_iff]
  simp only [coreConnA,hA,hB]

def coreRow (a b c d e f : ℕ) (p : Fin 4 × Fin 4) : ℕ :=
  if p=(0,1) then a else if p=(0,2) then b else if p=(0,3) then c
  else if p=(1,2) then d else if p=(1,3) then e else if p=(2,3) then f else 0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem core_coeff_H : ∀ p, coreCoeff pathCoreG pathCoreH p = coreRow 2 2 0 0 2 2 p := by
  intro p
  rw [coreCoeff_eq_dec _ _ coreAdjG coreAdjH coreAdjG_iff coreAdjH_iff]
  obtain ⟨i,j⟩:=p
  fin_cases i <;> fin_cases j <;> decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem core_coeff_01 : ∀ p, coreCoeff pathCoreG (pathCoreToggle 0 1) p = coreRow 4 2 1 0 0 0 p := by
  intro p
  rw [coreCoeff_eq_dec _ _ coreAdjG (coreAdjToggle 0 1) coreAdjG_iff (coreAdjToggle_iff 0 1)]
  obtain ⟨i,j⟩:=p
  fin_cases i <;> fin_cases j <;> decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem core_coeff_02 : ∀ p, coreCoeff pathCoreG (pathCoreToggle 0 2) p = coreRow 0 2 1 0 0 0 p := by
  intro p
  rw [coreCoeff_eq_dec _ _ coreAdjG (coreAdjToggle 0 2) coreAdjG_iff (coreAdjToggle_iff 0 2)]
  obtain ⟨i,j⟩:=p
  fin_cases i <;> fin_cases j <;> decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem core_coeff_03 : ∀ p, coreCoeff pathCoreG (pathCoreToggle 0 3) p = coreRow 0 1 3 0 1 0 p := by
  intro p
  rw [coreCoeff_eq_dec _ _ coreAdjG (coreAdjToggle 0 3) coreAdjG_iff (coreAdjToggle_iff 0 3)]
  obtain ⟨i,j⟩:=p
  fin_cases i <;> fin_cases j <;> decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem core_coeff_12 : ∀ p, coreCoeff pathCoreG (pathCoreToggle 1 2) p = coreRow 0 2 1 4 2 0 p := by
  intro p
  rw [coreCoeff_eq_dec _ _ coreAdjG (coreAdjToggle 1 2) coreAdjG_iff (coreAdjToggle_iff 1 2)]
  obtain ⟨i,j⟩:=p
  fin_cases i <;> fin_cases j <;> decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem core_coeff_13 : ∀ p, coreCoeff pathCoreG (pathCoreToggle 1 3) p = coreRow 0 0 1 0 2 0 p := by
  intro p
  rw [coreCoeff_eq_dec _ _ coreAdjG (coreAdjToggle 1 3) coreAdjG_iff (coreAdjToggle_iff 1 3)]
  obtain ⟨i,j⟩:=p
  fin_cases i <;> fin_cases j <;> decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem core_coeff_23 : ∀ p, coreCoeff pathCoreG (pathCoreToggle 2 3) p = coreRow 0 0 1 0 2 4 p := by
  intro p
  rw [coreCoeff_eq_dec _ _ coreAdjG (coreAdjToggle 2 3) coreAdjG_iff (coreAdjToggle_iff 2 3)]
  obtain ⟨i,j⟩:=p
  fin_cases i <;> fin_cases j <;> decide

def coreWeight (μ : ℚ) (i : Fin 4) : ℚ := if i=0 ∨ i=3 then μ else 1

noncomputable def weightedCore (Q L : SimpleGraph (Fin 4)) (μ : ℚ) : ℚ :=
  ∑ T ∈ (Finset.univ : Finset (Fin 4)).powerset,
    ∑ p ∈ coreBadPairs Q L T, coreWeight μ p.1 * coreWeight μ p.2

theorem weightedCore_coeff (Q L : SimpleGraph (Fin 4)) (μ : ℚ) :
    weightedCore Q L μ = ∑ p : Fin 4 × Fin 4,
      (coreCoeff Q L p : ℚ) * (coreWeight μ p.1 * coreWeight μ p.2) := by
  classical
  unfold weightedCore
  simp_rw [coreBadPairs,Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p hp
  unfold coreCoeff
  simp only [coreBadPairs,Finset.mem_filter,Finset.mem_univ,true_and]
  rw [←Finset.sum_filter]
  simp

theorem row_weighted (μ : ℚ) (a b c d e f : ℕ) :
    (∑ p : Fin 4 × Fin 4, (coreRow a b c d e f p : ℚ) *
      (coreWeight μ p.1 * coreWeight μ p.2)) =
      (a:ℚ)*μ + b*μ + c*μ^2 + d + e*μ + f*μ := by
  rw [←Finset.univ_product_univ,Finset.sum_product]
  simp [Fin.sum_univ_succ,coreRow,coreWeight]
  ring

theorem weightedCore_H (μ : ℚ) : weightedCore pathCoreG pathCoreH μ = 8*μ := by
  rw [weightedCore_coeff]
  simp_rw [core_coeff_H]
  rw [row_weighted]
  ring

theorem pathCoreToggle_symm (i j : Fin 4) : pathCoreToggle i j = pathCoreToggle j i := by
  have he : SimpleGraph.edge i j = SimpleGraph.edge j i := by
    ext x y
    rw [SimpleGraph.edge_adj,SimpleGraph.edge_adj]
    tauto
  by_cases h : pathCoreG.Adj i j
  · simp [pathCoreToggle,h,h.symm,he]
  · have h' : ¬pathCoreG.Adj j i := fun hh=>h hh.symm
    simp [pathCoreToggle,h,h',he]

theorem weightedCore_toggle_lower (μ : ℚ) (hμ : 0≤μ) {i j : Fin 4} (hne : i≠j) :
    μ^2+2*μ ≤ weightedCore pathCoreG (pathCoreToggle i j) μ := by
  have h01 : μ^2+2*μ ≤ weightedCore pathCoreG (pathCoreToggle 0 1) μ := by
    rw [weightedCore_coeff]; simp_rw [core_coeff_01]; rw [row_weighted]; norm_num; nlinarith [sq_nonneg μ]
  have h02 : μ^2+2*μ ≤ weightedCore pathCoreG (pathCoreToggle 0 2) μ := by
    rw [weightedCore_coeff]; simp_rw [core_coeff_02]; rw [row_weighted]; ring_nf; rfl
  have h03 : μ^2+2*μ ≤ weightedCore pathCoreG (pathCoreToggle 0 3) μ := by
    rw [weightedCore_coeff]; simp_rw [core_coeff_03]; rw [row_weighted]; norm_num; nlinarith [sq_nonneg μ]
  have h12 : μ^2+2*μ ≤ weightedCore pathCoreG (pathCoreToggle 1 2) μ := by
    rw [weightedCore_coeff]; simp_rw [core_coeff_12]; rw [row_weighted]; norm_num; nlinarith [sq_nonneg μ]
  have h13 : μ^2+2*μ ≤ weightedCore pathCoreG (pathCoreToggle 1 3) μ := by
    rw [weightedCore_coeff]; simp_rw [core_coeff_13]; rw [row_weighted]; ring_nf; rfl
  have h23 : μ^2+2*μ ≤ weightedCore pathCoreG (pathCoreToggle 2 3) μ := by
    rw [weightedCore_coeff]; simp_rw [core_coeff_23]; rw [row_weighted]; norm_num; nlinarith [sq_nonneg μ]
  fin_cases i <;> fin_cases j <;> first
    | exact (hne rfl).elim
    | exact h01 | exact h02 | exact h03 | exact h12 | exact h13 | exact h23
    | rw [pathCoreToggle_symm]; first | exact h01 | exact h02 | exact h03 | exact h12 | exact h13 | exact h23

#print axioms core_coeff_H
#print axioms core_coeff_01
#print axioms core_coeff_02
#print axioms core_coeff_03
#print axioms core_coeff_12
#print axioms core_coeff_13
#print axioms core_coeff_23
#print axioms weightedCore_H
#print axioms weightedCore_toggle_lower
end Q810.Counterexample
