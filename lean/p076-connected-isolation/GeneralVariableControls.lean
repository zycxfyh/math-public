/- Boundary controls for the general P076 optimum. Uncompiled candidates.
The first two examples separately exercise max(2q) and max(r);
the third recovers the old 17 vertex family optimum. -/
import GeneralVariableOptimum
namespace BlockIsolation.Variable
open Finset SimpleGraph
open scoped BigOperators ENat

theorem high_q_min :
    connectorMinimum 5 4 (by decide)=5 :=
  connectorMinimum_from_adjacent (by decide) (by unfold feasibleTotal balancedCapacity; decide) (by unfold balancedCapacity; decide)

theorem high_r_min :
    connectorMinimum 2 18 (by decide)=9 :=
  connectorMinimum_from_adjacent (by decide) (by unfold feasibleTotal balancedCapacity; decide) (by unfold balancedCapacity; decide)

theorem special_min :
    connectorMinimum 2 5 (by decide)=5 :=
  connectorMinimum_from_adjacent (by decide) (by unfold feasibleTotal balancedCapacity; decide) (by unfold balancedCapacity; decide)

/-- Substitute the exact total before elaborating dependent graph types. -/
theorem general_actual_at_explicit_total {q r l M:ℕ}
    (hq:2≤q)(hr:2≤r)(hl:2*r-2≤l)(hM:optimumTotal q r l hq=M):
    let t:=balancedConnectors q M
    let s:Fin q→ℕ:=fun _=>l+1-r
    let k:Fin q→ℕ:=fun _=>r
    (∀ x,0<t x∧0<s x∧r≤k x) ∧
    (graph t s k).IsEdgeConnected (l:ℕ∞) ∧
    ¬(graph t s k).IsEdgeConnected ((l+1:ℕ):ℕ∞) ∧
    NativeIsolationExactly (graph t s k) r (2*q) ∧
    (∀ z:ℕ,VertexConnectedAtLeast (graph t s k) z↔z≤min (M/q) (l+1-r)) ∧
    Fintype.card (V t s k)=q*(l+1)+M:=by
  subst M
  exact general_actual_attained hq hr hl

theorem high_q_least_order : IsLeast (variableOrdersWith 5 3 4) 35 := by
  simpa [optimumTotal,high_q_min] using
    (general_actual_minimum 5 3 4 (by decide) (by decide) (by decide))

theorem high_r_least_order : IsLeast (variableOrdersWith 2 10 18) 48 := by
  simpa [optimumTotal,high_r_min] using
    (general_actual_minimum 2 10 18 (by decide) (by decide) (by decide))

theorem special_least_order : IsLeast (variableOrdersWith 2 3 5) 17 := by
  simpa [optimumTotal,special_min] using
    (general_actual_minimum 2 3 5 (by decide) (by decide) (by decide))

/-- Real min graph order at q=5,r=3,l=4: T*=5 is too small for the
global order optimum, so the exact optimizer takes ten connectors. -/
theorem high_q_actual_witness :
    let t:=balancedConnectors 5 10
    let s:Fin 5→ℕ:=fun _=>2
    let k:Fin 5→ℕ:=fun _=>3
    (∀ x,0<t x∧0<s x∧3≤k x) ∧
    (graph t s k).IsEdgeConnected (4:ℕ∞) ∧
    ¬(graph t s k).IsEdgeConnected (5:ℕ∞) ∧
    NativeIsolationExactly (graph t s k) 3 10 ∧
    (∀ z:ℕ,VertexConnectedAtLeast (graph t s k) z↔z≤2) ∧
    Fintype.card (V t s k)=35:=by
  have hM:optimumTotal 5 3 4 (by decide)=10:=by simp [optimumTotal,high_q_min]
  simpa using (general_actual_at_explicit_total (q:=5) (r:=3) (l:=4) (M:=10) (by decide) (by decide) (by decide) hM)

/-- Real min graph order q=2,r=10,l=18, where T*=9<r. Exact edge
threshold 18, vertex threshold 5, and total 10-clique isolation 4. -/
theorem high_r_actual_witness :
    let t:=balancedConnectors 2 10
    let s:Fin 2→ℕ:=fun _=>9
    let k:Fin 2→ℕ:=fun _=>10
    (∀ x,0<t x∧0<s x∧10≤k x) ∧
    (graph t s k).IsEdgeConnected (18:ℕ∞) ∧
    ¬(graph t s k).IsEdgeConnected (19:ℕ∞) ∧
    NativeIsolationExactly (graph t s k) 10 4 ∧
    (∀ z:ℕ,VertexConnectedAtLeast (graph t s k) z↔z≤5) ∧
    Fintype.card (V t s k)=48:=by
  have hM:optimumTotal 2 10 18 (by decide)=10:=by simp [optimumTotal,high_r_min]
  simpa using (general_actual_at_explicit_total (q:=2) (r:=10) (l:=18) (M:=10) (by decide) (by decide) (by decide) hM)

/-- The high-edge-threshold assumption cannot simply be dropped: at
q=2,r=5,l=2, the formula would give 11, but any qualifying positive
block family has at least 14 vertices. This is a true negative scope
control, not an incorrect claim of an 11-vertex graph. -/
theorem low_l_min :
    connectorMinimum 2 2 (by decide)=3 :=
  connectorMinimum_from_adjacent (by decide) (by unfold feasibleTotal balancedCapacity; decide) (by unfold balancedCapacity; decide)

theorem low_l_candidate_formula :
    2*(2+1)+optimumTotal 2 5 2 (by decide)=11:=by
  simp [optimumTotal,low_l_min]

theorem low_l_negative : 11∉variableOrdersWith 2 5 2:=by
  intro hn
  obtain ⟨t,s,k,hp,he,hcard⟩:=hn
  have hblock:∀ i:Fin 2,7≤t i+(s i+k i):=by
    intro i
    obtain ⟨ht,hs,hk⟩:=hp i
    omega
  have hsum:(∑ i:Fin 2,(7:ℕ))≤∑ i:Fin 2,(t i+(s i+k i)):=
    Finset.sum_le_sum (fun i _=>hblock i)
  have hh:14≤variableGraphOrder t s k:=by
    simpa [variableGraphOrder,Finset.sum_add_distrib] using hsum
  rw [←order_eq,hcard] at hh
  omega


/-- Original k=2 boundary, where the optimum uses two connectors per
block although three total connectors already satisfy the whole-block cut. -/
theorem r2_min : connectorMinimum 3 2 (by decide)=3 :=
  connectorMinimum_from_adjacent (by decide) (by unfold feasibleTotal balancedCapacity; decide) (by unfold balancedCapacity; decide)

theorem r2_least_order : IsLeast (variableOrdersWith 3 2 2) 15 := by
  simpa [optimumTotal,r2_min] using
    (general_actual_minimum 3 2 2 (by decide) (by decide) (by decide))

theorem r2_actual_witness :
    let t:=balancedConnectors 3 6
    let s:Fin 3→ℕ:=fun _=>1
    let k:Fin 3→ℕ:=fun _=>2
    (∀ x,0<t x∧0<s x∧2≤k x) ∧
    (graph t s k).IsEdgeConnected (2:ℕ∞) ∧
    ¬(graph t s k).IsEdgeConnected (3:ℕ∞) ∧
    NativeIsolationExactly (graph t s k) 2 6 ∧
    (∀ z:ℕ,VertexConnectedAtLeast (graph t s k) z↔z≤1) ∧
    Fintype.card (V t s k)=15:=by
  have hM:optimumTotal 3 2 2 (by decide)=6:=by simp [optimumTotal,r2_min]
  simpa using (general_actual_at_explicit_total (q:=3) (r:=2) (l:=2) (M:=6) (by decide) (by decide) (by decide) hM)

#print axioms r2_least_order
#print axioms r2_actual_witness

#check general_actual_minimum
#check general_actual_attained
#print axioms general_actual_minimum
#print axioms high_q_actual_witness
#print axioms high_r_actual_witness
#print axioms special_least_order
#print axioms low_l_negative
end BlockIsolation.Variable

