import RankFivePlenaryBound

noncomputable section
namespace RankFiveSharpThreeDegree
open RankFivePlenaryDegree MvPolynomial
open scoped BigOperators
variable {K:Type*} [Field K] {m n:ℕ}

/-- Weighted per-coordinate bound, reusing the qualified polynomial
degree estimates. Zero coefficients have zero cost even when an
otherwise valid linear/strict-arrow edge could violate the bound. -/
theorem step_budget (d:Data K m n) (cap:Fin n→ℕ)
    (hcap:∀i,1≤cap i)
    (hμ:∀i j k,d.wμ i j k≠0→2≤cap i)
    (hB:∀i j,d.wB i j≠0→cap j≤cap i)
    (hA:∀i u j,d.wA i u j≠0→1+cap j≤cap i)
    (x:State K m n) (hu:∀i,(x.1 i).totalDegree≤1)
    (hw:∀i,(x.2 i).totalDegree≤cap i) :
    (∀i,((step d x).1 i).totalDegree≤1) ∧
    (∀i,((step d x).2 i).totalDegree≤cap i) := by
  constructor
  · intro i
    change (C (d.ua i)+∑j,C (d.uE i j)*x.1 j).totalDegree≤1
    apply deg_add_le (by simp)
    apply totalDegree_finsetSum_le
    intro j _
    exact deg_const_mul_le _ (hu j)
  · intro i
    have h0:(C (d.wd i):P K m n).totalDegree≤cap i:=by simp
    have h1:(∑j,C (d.wC i j)*x.1 j).totalDegree≤cap i:=by
      apply totalDegree_finsetSum_le
      intro j _
      exact deg_const_mul_le _ ((hu j).trans (hcap i))
    have h2:(∑j,∑k,C (d.wμ i j k)*x.1 j*x.1 k).totalDegree≤cap i:=by
      apply totalDegree_finsetSum_le
      intro j _
      apply totalDegree_finsetSum_le
      intro k _
      by_cases hz:d.wμ i j k=0
      · simp [hz]
      · exact (deg_const_two_mul_le _ (hu j) (hu k)).trans (hμ i j k hz)
    have h3:(∑j,C (d.wB i j)*x.2 j).totalDegree≤cap i:=by
      apply totalDegree_finsetSum_le
      intro j _
      by_cases hz:d.wB i j=0
      · simp [hz]
      · exact deg_const_mul_le _ ((hw j).trans (hB i j hz))
    have h4:(∑u,∑j,C (d.wA i u j)*x.1 u*x.2 j).totalDegree≤cap i:=by
      apply totalDegree_finsetSum_le
      intro u _
      apply totalDegree_finsetSum_le
      intro j _
      by_cases hz:d.wA i u j=0
      · simp [hz]
      · exact (deg_const_two_mul_le _ (hu u) (hw j)).trans (hA i u j hz)
    exact deg_add_le (deg_add_le (deg_add_le (deg_add_le h0 h1) h2) h3) h4

theorem iterate_budget (d:Data K m n) (cap:Fin n→ℕ)
    (hcap:∀i,1≤cap i)
    (hμ:∀i j k,d.wμ i j k≠0→2≤cap i)
    (hB:∀i j,d.wB i j≠0→cap j≤cap i)
    (hA:∀i u j,d.wA i u j≠0→1+cap j≤cap i) (k:ℕ):
    (∀i,((iterate d k).1 i).totalDegree≤1) ∧
    (∀i,((iterate d k).2 i).totalDegree≤cap i) := by
  induction k with
  | zero => exact ⟨fun i=>by simp [iterate,initial],fun i=>by simpa [iterate,initial] using hcap i⟩
  | succ k ih => exact step_budget d cap hcap hμ hB hA _ ih.1 ih.2

/-- Independent three-coordinate guarded bound. Ascending W flag order
means the only possible degree-four chain is quadratic at W2,
then A12, then A01. If any factor is zero, a valid native budget
exists, and all literal polynomial iterates have degree <=3. -/
theorem missing_chain_degree_three (d:Data K 1 3)
    (hz:d.wμ 2 0 0*d.wA 1 0 2*d.wA 0 0 1=0) :
    ∀k,(∀i,((iterate d k).1 i).totalDegree≤3)∧
       (∀i,((iterate d k).2 i).totalDegree≤3) := by
  have hbudget:∃cap:Fin 3→ℕ,
      (∀i,1≤cap i)∧(∀i,cap i≤3)∧
      (∀i j k,d.wμ i j k≠0→2≤cap i)∧
      (∀i j,d.wB i j≠0→cap j≤cap i)∧
      (∀i u j,d.wA i u j≠0→1+cap j≤cap i) := by
    rcases mul_eq_zero.mp hz with h|h01
    · rcases mul_eq_zero.mp h with hμ|h12
      · refine ⟨![3,2,1],?_,?_,?_,?_,?_⟩
        · intro i; fin_cases i <;> decide
        · intro i; fin_cases i <;> decide
        · intro i j k h; fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all
        · intro i j h
          have hji:¬ (j < i):=fun hl=>h (d.Bguard i j hl)
          fin_cases i <;> fin_cases j <;> simp_all
        · intro i u j h
          have hji:¬ (j ≤ i):=fun hl=>h (d.Aguard i u j hl)
          fin_cases i <;> fin_cases j <;> simp_all
      · refine ⟨![3,2,2],?_,?_,?_,?_,?_⟩
        · intro i; fin_cases i <;> decide
        · intro i; fin_cases i <;> decide
        · intro i j k h; fin_cases i <;> decide
        · intro i j h
          have hji:¬ (j < i):=fun hl=>h (d.Bguard i j hl)
          fin_cases i <;> fin_cases j <;> simp_all
        · intro i u j h
          have hji:¬ (j ≤ i):=fun hl=>h (d.Aguard i u j hl)
          fin_cases i <;> fin_cases u <;> fin_cases j <;> simp_all
    · refine ⟨![3,3,2],?_,?_,?_,?_,?_⟩
      · intro i; fin_cases i <;> decide
      · intro i; fin_cases i <;> decide
      · intro i j k h; fin_cases i <;> decide
      · intro i j h
        have hji:¬ (j < i):=fun hl=>h (d.Bguard i j hl)
        fin_cases i <;> fin_cases j <;> simp_all
      · intro i u j h
        have hji:¬ (j ≤ i):=fun hl=>h (d.Aguard i u j hl)
        fin_cases i <;> fin_cases u <;> fin_cases j <;> simp_all
  obtain ⟨cap,hcap,h3,hμ,hB,hA⟩:=hbudget
  intro k
  obtain ⟨hu,hw⟩:=iterate_budget d cap hcap hμ hB hA k
  exact ⟨fun i=>(hu i).trans (by decide),fun i=>(hw i).trans (h3 i)⟩

#print axioms step_budget
#print axioms iterate_budget
#print axioms missing_chain_degree_three
end RankFiveSharpThreeDegree
