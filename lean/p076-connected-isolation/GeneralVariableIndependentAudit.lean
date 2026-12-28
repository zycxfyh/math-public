import GeneralVariableControls
namespace BlockIsolation.Variable
open SimpleGraph
open scoped BigOperators ENat

/-- Final native mathematical statement. The connector minimum is a
genuine least feasible total, and the graph minimum is a genuine least
element of the set of orders of actual edge-connected block graphs. -/
theorem original_high_edge_family_order (q r l:ℕ)(hq:2≤q)(hr:2≤r)(hl:2*r-2≤l):
    IsLeast {T:ℕ|q≤T∧l≤(T/q)*(T-T/q)} (connectorMinimum q l hq) ∧
    IsLeast {n:ℕ|∃ t s k:Fin q→ℕ,
      (∀ x,0<t x∧0<s x∧r≤k x)∧
      (graph t s k).IsEdgeConnected (l:ℕ∞)∧Fintype.card (V t s k)=n}
      (q*(l+1)+max (connectorMinimum q l hq) (max (2*q) r)) :=
  ⟨connectorMinimum_spec q l hq,general_actual_minimum q r l hq hr hl⟩

/-- True strict native lower-bound control, not just arithmetic equality. -/
theorem r2_wrong_order_negative : 14∉variableOrdersWith 3 2 2:=by
  intro h
  have hle:=r2_least_order.2 h
  omega

#check original_high_edge_family_order
#check general_actual_attained
#check r2_actual_witness
#check high_q_actual_witness
#check high_r_actual_witness
#check low_l_negative
#print axioms original_high_edge_family_order
#print axioms general_actual_attained
#print axioms r2_actual_witness
#print axioms r2_wrong_order_negative
#print axioms high_q_actual_witness
#print axioms high_r_actual_witness
#print axioms special_least_order
#print axioms low_l_negative
end BlockIsolation.Variable

