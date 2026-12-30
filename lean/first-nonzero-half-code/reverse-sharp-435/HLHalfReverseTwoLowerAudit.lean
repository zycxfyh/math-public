import HLHalfReverseTwoLower
namespace HLHalf.ReverseTwoLowerAudit
open HLHalf HLHalf.Fiber HLHalf.ReverseTwoLocal HLHalf.ReverseTwoLower

def orthant (p:NPair):ZPair:=((p.1:Int),(p.2:Int))
-- A concrete injective one-direction edge embedding exists when onto is removed.
theorem orthant_inj : OrbitInj orthant:=by
  intro p q h
  rcases p with ⟨a,b⟩
  rcases q with ⟨c,d⟩
  simp only [ZOrbit,orthant,zneg,Prod.fst,Prod.snd,Prod.mk.injEq] at h
  rcases h with ⟨ha,hb⟩|⟨ha,hb⟩ <;> apply Prod.ext <;> omega
theorem orthant_edges : EdgePreserving orthant:=by
  intro p q h
  rcases p with ⟨a,b⟩
  rcases q with ⟨c,d⟩
  simp only [NNear,nd,ab,max_def,Prod.fst,Prod.snd] at h
  simp only [ZNear,zd,pairDist,zneg,orthant,ab,max_def,min_def,Prod.fst,Prod.snd]
  omega
theorem orthant_misses_negative_diagonal : ∀ p:NPair,¬ ZOrbit (orthant p) Cm:=by
  intro p h
  rcases p with ⟨a,b⟩
  rcases h with h|h
  · have hh:=congrArg Prod.snd h
    change (b:Int) = -1 at hh
    omega
  · have hh:=congrArg Prod.fst h
    change (a:Int) = -1 at hh
    omega
theorem common_axis_control:
    ZNear ReverseTwoLocal.A Cp ∧ ZNear ReverseTwoLocal.A Cm ∧ ZNear ReverseTwoLocal.B Cp ∧ ZNear ReverseTwoLocal.B Cm:=by
  unfold ZNear
  decide
theorem distinct_diagonal_control:¬ ZOrbit Cp Cm:=by
  unfold ZOrbit
  decide

#check no_adjacent_orbit_bijection
#check inverse_bound_at_least_four
#check sharp_inverse_constant_two
#print axioms zero_neighbors
#print axioms axes_common
#print axioms plus_neighbors
#print axioms minus_neighbors
#print axioms diagonals_common
#print axioms source_three
#print axioms two_class_collision
#print axioms forbidden_diagonals
#print axioms no_adjacent_orbit_bijection
#print axioms restrict_pair_orbit
#print axioms inverse_bound_at_least_four
#print axioms sharp_inverse_constant_two
#print axioms orthant_inj
#print axioms orthant_edges
#print axioms orthant_misses_negative_diagonal
#print axioms common_axis_control
#print axioms distinct_diagonal_control
end HLHalf.ReverseTwoLowerAudit
