import P032RadicalRank
namespace P032
variable (K : Type*) [Field K]

def unitLift (n : ℕ) : Top K n →ₗ[K] Rad K 1 n where
  toFun x i := x i.2
  map_add' x y := rfl
  map_smul' a x := rfl

theorem unit_exact (n : ℕ) :
    ExactSlice K (unitLift K n) (unitLift K n) := by
  intro x
  constructor
  · intro h
    have hd : unitLift K n x.1=0 := congrArg Prod.snd h
    have ht : x.1=0 := by
      funext i
      have hi := congrFun hd (0,i)
      exact hi
    refine ⟨(fun i=>x.2 (0,i),0),?_⟩
    apply Prod.ext
    · exact ht.symm
    · funext i
      have h0 : i.1=0 := Subsingleton.elim _ _
      change x.2 (0,i.2)=x.2 i
      have hp : (0,i.2)=i := Prod.ext h0.symm rfl
      rw [hp]
  · rintro ⟨y,hy⟩
    have ht : (0:Top K n)=x.1 := congrArg Prod.fst hy
    simp [diff,←ht]

/-- Positive actual coordinate exactness at each degree of the
rank-one radical model. A gap at the previous generator level prevents
a strict factorization even though the full resolution is exact. -/
theorem unit_gap_control :
    ¬ ∃ (B : Rad K 1 0 →ₗ[K] Rad K 1 1)
        (G : Top K 1 →ₗ[K] Rad K 1 0),
        (unitLift K 1).comp LinearMap.id=B.comp G := by
  rintro ⟨B,G,h⟩
  exact strict_gap_impossible K (unitLift K 1) (unitLift K 1)
    (unit_exact K 1) LinearMap.id Function.injective_id B G h (by decide)

/-- Without exactness the dimension filter is false: zero maps factor
through the zero generator space while V_n is one-dimensional. -/
theorem nonexact_zero_control :
    ∃ (D : Top K 1 →ₗ[K] Rad K 1 1)
      (U : Top K 1 →ₗ[K] Rad K 1 1)
      (B : Rad K 1 0 →ₗ[K] Rad K 1 1)
      (G : Top K 1 →ₗ[K] Rad K 1 0),
      D.comp LinearMap.id=B.comp G ∧ ¬ExactSlice K D U := by
  refine ⟨0,0,0,0,by simp,?_⟩
  intro h
  have hi := exact_injective K (0:Top K 1 →ₗ[K] Rad K 1 1) 0 h
  have ht : (0:Top K 1)=(fun _=>1) := hi (by simp)
  exact zero_ne_one (congrFun ht 0)

#print axioms unit_exact
#print axioms unit_gap_control
#print axioms nonexact_zero_control
end P032

