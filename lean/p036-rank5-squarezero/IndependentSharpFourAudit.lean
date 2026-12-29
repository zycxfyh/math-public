import RankFiveSharpFourDegree

noncomputable section
namespace IndependentSharpFourAudit
open RankFiveSharpFourWitness RankFiveSharpFourDegree RankFiveAmbientRank RankFivePlenaryDegree MvPolynomial
open scoped BigOperators

/-- Independent original literal polynomial evaluation at coordinate z,
not just a symbolic coordinate bound disconnected from multiplication. -/
theorem literal_degree_four :
    ((iterate recurrence 3).2 0).totalDegree=4 ∧
      ∀u:Fin 1→ℚ,∀w:Fin 6→ℚ,
        eval (Sum.elim u w) ((iterate recurrence 3).2 0)=
          (literal^[3] (encode u w)) 7 := by
  refine ⟨exact_degree_four,?_⟩
  intro u w
  rw [real_iterate]
  exact congrFun (congrArg Prod.snd (eval_iterate recurrence u w 3)) 0

theorem three_not_uniform : ¬∀k,∀i,((iterate recurrence k).2 i).totalDegree≤3 := by
  intro h
  have hh:=h 3 0
  rw [exact_degree_four] at hh
  omega

/-- Remove the negative n·p entry from both symmetric positions.
The exact universal proclaimed rank identity then has a genuine
counterexample at x=e+n, with no numeric enumeration or solver. -/
def mutantProd (x y:V):V := prod x y+(x 1*y 5+x 5*y 1) • b 4
def mutantPP (x:V):ℕ→V
  | 0=>x
  | k+1=>mutantProd x (mutantPP x k)
def mutantResidual (x:V):V :=
  mutantPP x 4+∑i∈Finset.range 4,(coeff i*(wt x)^(4-i)) • mutantPP x i
theorem mutation_rejected : mutantResidual (b 0+b 1) 4 ≠ 0 := by
  norm_num [mutantResidual,mutantPP,mutantProd,prod,coeff,wt,b,
    Finset.sum_range_succ,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Matrix.vecHead,Matrix.vecTail]

#check @exact_rank_five
#check @witness_structure
#check @witness_dimensions
#check @witness_global_degree
#check @literal_degree_four
#print axioms exact_rank_five
#print axioms witness_structure
#print axioms witness_dimensions
#print axioms generation
#print axioms noncommuting_control
#print axioms square_chain
#print axioms witness_global_degree
#print axioms literal_degree_four
#print axioms three_not_uniform
#print axioms mutation_rejected
end IndependentSharpFourAudit
