/- Exact parameter optimization for P076, not a theorem that arbitrary
heterogeneous graph connectivity equals the four cut inequalities.
The uniform part consumes the verified actual-graph equivalence. -/
import ExactIndependentAudit
namespace BlockIsolation
open Finset
open scoped BigOperators ENat

def targetEdge (q m : ℕ) : ℕ := (q-1)*m*m+1

def variableGraphOrder {q : ℕ} (t s k : Fin q → ℕ) : ℕ :=
  (∑ i, t i) + (∑ i, (s i + k i))

/-- Four necessary-and-on-paper-sufficient parameter constraints, only an
arithmetic interface here; a separate native heterogeneous graph theorem is needed. -/
def VariableCutFeasible {q : ℕ} (t s k : Fin q → ℕ) (l : ℕ) : Prop :=
  (∀ i, 0<t i ∧ 0<s i ∧ 3≤k i) ∧ ∀ i,
    l≤t i*s i ∧ l≤k i+s i-1 ∧ l≤(∑ j, t j)-1+s i ∧ l≤t i*((∑ j, t j)-t i)

theorem mul_sub_one (q m : ℕ) (hq : 1≤q) : q*m-m=(q-1)*m := by
  have h : (q-1+1)*m=q*m := by rw [show q-1+1=q by omega]
  rw [Nat.add_mul,one_mul] at h
  omega

theorem targetEdge_ge_five {q m : ℕ} (hq : 2≤q) (hm : 2≤m) : 5≤targetEdge q m := by
  unfold targetEdge
  have h1 : m*m≤(q-1)*m*m := by
    have h : 1*m≤(q-1)*m := Nat.mul_le_mul_right _ (by omega)
    simpa using Nat.mul_le_mul_right m h
  have h2 : 4≤m*m := by
    have h : 2*2≤m*m := Nat.mul_le_mul hm hm
    exact h
  omega

theorem variable_connector_sum_lower {q m : ℕ} (hq : 2≤q) (hm : 2≤m)
    (t : Fin q→ℕ) (h : ∀ i, targetEdge q m ≤ t i*((∑ j,t j)-t i)) :
    q*m+1 ≤ ∑ i,t i := by
  classical
  let T : ℕ := ∑ i,t i
  by_contra hn
  have hT : T≤q*m := by omega
  have hex : ∃ i, t i≤m := by
    by_contra! hbad
    have hsum : (∑ i : Fin q, (m+1))≤T := by
      exact Finset.sum_le_sum (fun i _ => by have := hbad i; omega)
    have hmul : q*(m+1)≤T := by simpa using hsum
    rw [Nat.mul_add,Nat.mul_one] at hmul
    omega
  obtain ⟨i,hi⟩ := hex
  have hqm : q*m-m=(q-1)*m := mul_sub_one q m (by omega)
  have hle : m≤q*m-m := by
    rw [hqm]
    have h1 : 1*m≤(q-1)*m := Nat.mul_le_mul_right _ (by omega)
    simpa using h1
  have hsum : m+(q*m-m)=q*m := by omega
  have hbound : t i*(T-t i)≤(q-1)*m*m := by
    calc
      _ ≤ t i*(q*m-t i) := Nat.mul_le_mul_left _ (Nat.sub_le_sub_right hT _)
      _ = t i*(m+(q*m-m)-t i) := by rw [hsum]
      _ ≤ m*(q*m-m) := cross_product_lower m (q*m-m) (t i) hi (hi.trans hle)
      _ = (q-1)*m*m := by rw [hqm]; ring
  have hh := h i
  unfold targetEdge at hh
  change (q-1)*m*m+1 ≤ t i*(T-t i) at hh
  omega

theorem variable_feasible_order_lower {q m : ℕ} (hq : 2≤q) (hm : 2≤m)
    (t s k : Fin q→ℕ) (h : VariableCutFeasible t s k (targetEdge q m)) :
    q*(targetEdge q m+m+1)+1≤variableGraphOrder t s k := by
  have hT := variable_connector_sum_lower hq hm t (fun i => (h.2 i).2.2.2)
  have hlocal : ∀ i, targetEdge q m+1≤s i+k i := by
    intro i
    have h1 := (h.2 i).2.1
    have h2 := (h.1 i).2.2
    omega
  have hsum : (∑ i:Fin q,(targetEdge q m+1))≤∑ i:Fin q,(s i+k i) :=
    Finset.sum_le_sum (fun i _=>hlocal i)
  have hL : q*(targetEdge q m+1)≤∑ i:Fin q,(s i+k i) := by simpa using hsum
  unfold variableGraphOrder
  rw [show q*(targetEdge q m+m+1)=q*m+q*(targetEdge q m+1) by ring]
  omega

/-- One oversized connector group; all others have size m. -/
def raisedConnectors {q : ℕ} (first : Fin q) (m : ℕ) (i : Fin q) : ℕ :=
  m + if i=first then 1 else 0

theorem raised_sum {q : ℕ} (first : Fin q) (m : ℕ) :
    (∑ i,raisedConnectors first m i)=q*m+1 := by
  classical
  simp [raisedConnectors,Finset.sum_add_distrib]

theorem raised_feasible {q m : ℕ} (hq : 2≤q) (hm : 2≤m) (first : Fin q) :
    VariableCutFeasible (raisedConnectors first m) (fun _=>targetEdge q m-2) (fun _=>3) (targetEdge q m) := by
  classical
  let l:=targetEdge q m
  have hl : 5≤l := targetEdge_ge_five hq hm
  have hqm : q*m-m=(q-1)*m := mul_sub_one q m (by omega)
  have hplus : q*m=(q-1)*m+m := by
    calc
      _ = (q-1+1)*m := by rw [show q-1+1=q by omega]
      _ = _ := by ring
  have hprod : m≤q*m := by
    have hh : 1*m≤q*m := Nat.mul_le_mul_right _ (by omega)
    simpa using hh
  constructor
  · intro i
    change 0<raisedConnectors first m i ∧ 0<l-2 ∧ 3≤3
    unfold raisedConnectors
    exact ⟨by omega,by omega,by omega⟩
  · intro i
    change l≤raisedConnectors first m i*(l-2) ∧ l≤3+(l-2)-1 ∧
      l≤(∑ j,raisedConnectors first m j)-1+(l-2) ∧
      l≤raisedConnectors first m i*((∑ j,raisedConnectors first m j)-raisedConnectors first m i)
    rw [raised_sum]
    have hti : m≤raisedConnectors first m i := by unfold raisedConnectors; omega
    refine ⟨?_,by omega,?_,?_⟩
    · have hmul : 2*(l-2)≤raisedConnectors first m i*(l-2) :=
        Nat.mul_le_mul_right _ (hm.trans hti)
      omega
    · omega
    · unfold raisedConnectors
      by_cases he:i=first
      · simp only [if_pos he]
        rw [show q*m+1-(m+1)=(q-1)*m by omega]
        change (q-1)*m*m+1≤(m+1)*((q-1)*m)
        have hpos : 1≤(q-1)*m := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
        have hex : (m+1)*((q-1)*m)=(q-1)*m*m+(q-1)*m := by ring
        omega
      · simp only [if_neg he,Nat.add_zero]
        rw [show q*m+1-m=(q-1)*m+1 by omega]
        change (q-1)*m*m+1≤m*((q-1)*m+1)
        have hex : m*((q-1)*m+1)=(q-1)*m*m+m := by ring
        omega

theorem variable_order_attained {q m : ℕ} (hq : 2≤q) (hm : 2≤m) (first : Fin q) :
    variableGraphOrder (raisedConnectors first m) (fun _=>targetEdge q m-2) (fun _=>3) =
      q*(targetEdge q m+m+1)+1 := by
  have hl:=targetEdge_ge_five hq hm
  unfold variableGraphOrder
  rw [raised_sum]
  have hlocal : (∑ i:Fin q,(targetEdge q m-2+3)) = q*(targetEdge q m+1) := by
    rw [show targetEdge q m-2+3=targetEdge q m+1 by omega]
    simp
  change q*m+1+(∑ i:Fin q,(targetEdge q m-2+3))=q*(targetEdge q m+m+1)+1
  rw [hlocal]
  ring

/-- Exact minimum for the arithmetic heterogeneous model. -/
theorem variable_parameter_minimum {q m : ℕ} (hq : 2≤q) (hm : 2≤m) :
    (∃ t s k:Fin q→ℕ, VariableCutFeasible t s k (targetEdge q m) ∧
      variableGraphOrder t s k = q*(targetEdge q m+m+1)+1) ∧
    ∀ t s k:Fin q→ℕ, VariableCutFeasible t s k (targetEdge q m) →
      q*(targetEdge q m+m+1)+1≤variableGraphOrder t s k := by
  let first : Fin q := ⟨0,by omega⟩
  exact ⟨⟨_,_,_,raised_feasible hq hm first,variable_order_attained hq hm first⟩,
    fun t s k h=>variable_feasible_order_lower hq hm t s k h⟩

#print axioms variable_connector_sum_lower
#print axioms raised_feasible
#print axioms variable_feasible_order_lower
#print axioms variable_order_attained
#print axioms variable_parameter_minimum
end BlockIsolation

