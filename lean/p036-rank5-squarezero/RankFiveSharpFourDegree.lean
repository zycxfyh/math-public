import RankFiveSharpFourWitness
import RankFiveSharpThreeDegree

noncomputable section
namespace RankFiveSharpFourDegree
open RankFiveSharpFourWitness RankFivePlenaryDegree MvPolynomial
open scoped BigOperators

/-- W ascending flag order z,a,p,q,v,w. Signed recurrence is actual
nonassociative square on the weight-one hyperplane. -/
def recurrence : Data ℚ 1 6 where
  ua _:=1
  uE _ _:=1
  wd _:=0
  wC i _:=if i=4 then 2 else 0
  wμ i _ _:=if i=5 then 1 else 0
  wB i j:=if i=j then 1 else if (i=2 ∧ j=4) ∨ (i=3 ∧ j=5) ∨ (i=1 ∧ j=3) then 2 else 0
  wA i _ j:=if (i=1 ∧ j=5) ∨ (i=0 ∧ j=1) then 2 else if i=1 ∧ j=2 then -2 else 0
  Bguard i j h:=by fin_cases i <;> fin_cases j <;> simp_all
  Aguard i u j h:=by fin_cases i <;> fin_cases j <;> simp_all

def encode (u:Fin 1→ℚ) (w:Fin 6→ℚ) : V:=
  ![1,u 0,w 4,w 5,w 1,w 2,w 3,w 0]
theorem recurrence_real (u:Fin 1→ℚ) (w:Fin 6→ℚ) :
    let y:=stepVal recurrence (u,w)
    m (encode u w) (encode u w)=encode y.1 y.2 := by
  funext i
  fin_cases i <;> simp [recurrence,stepVal,encode,m_apply,prod,Fin.sum_univ_succ] <;> ring
def literal : V→V:=fun x=>m x x
theorem real_iterate (u:Fin 1→ℚ) (w:Fin 6→ℚ) (k:ℕ) :
    literal^[k] (encode u w)=
      encode ((stepVal recurrence)^[k] (u,w)).1 ((stepVal recurrence)^[k] (u,w)).2 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply',ih,Function.iterate_succ_apply']
    exact recurrence_real _ _
theorem witness_global_degree :
    ∀k,(∀i,((iterate recurrence k).1 i).totalDegree≤4)∧
       (∀i,((iterate recurrence k).2 i).totalDegree≤4) := by
  let cap:Fin 6→ℕ:=![4,3,1,2,1,2]
  have hp:∀k,(∀i,((iterate recurrence k).1 i).totalDegree≤1)∧
      (∀j,((iterate recurrence k).2 j).totalDegree≤cap j) :=
    fun k=>RankFiveSharpThreeDegree.iterate_budget recurrence cap
      (by intro i; fin_cases i <;> decide)
      (by intro i j l h; fin_cases i <;> fin_cases j <;> fin_cases l <;> simp_all [recurrence,cap])
      (by intro i j h; fin_cases i <;> fin_cases j <;> simp_all [recurrence,cap])
      (by intro i u j h; fin_cases i <;> fin_cases u <;> fin_cases j <;> simp_all [recurrence,cap]) k
  intro k
  obtain ⟨hU,hW⟩:=hp k
  refine ⟨fun i=>(hU i).trans (by decide),fun i=>(hW i).trans ?_⟩
  fin_cases i <;> decide

abbrev R := P ℚ 1 6
def x : R := X (Sum.inl 0)
def wvar (i:Fin 6) : R := X (Sum.inr i)
def remainder : R :=
    C 12*x^3+C 8*x^2+wvar 0+(C 6*x+C 6)*wvar 1+
    (C 12*x^2+C 24*x+C 8)*(-wvar 2)+(C 12*x+C 20)*wvar 3+
    (C 8*x^2+C 24*x+C 16)*(-wvar 4)+(C 12*x^2+C 32*x+C 24)*wvar 5

theorem third_z_exact :
    (iterate recurrence 3).2 0=C 4*x^4+remainder := by
  simp [iterate,step,initial,recurrence,x,wvar,remainder,Fin.sum_univ_succ,map_ofNat] <;> ring

theorem remainder_degree : remainder.totalDegree≤3 := by
  have hx:x.totalDegree=1:=by simp [x]
  have hxi(j:ℕ):(x^j).totalDegree=j:=by simp [x,totalDegree_X_pow]
  have hw(i:Fin 6):(wvar i).totalDegree=1:=by simp [wvar]
  have hn(i:Fin 6):(-wvar i).totalDegree≤1:=by
    have he:(-wvar i:R)=C (-1)*wvar i:=by simp
    rw [he]
    exact deg_const_mul_le _ (hw i).le
  have hx2:x.totalDegree≤2:=by rw [hx]; decide
  have hpow2:(x^2).totalDegree≤2:=by rw [hxi]
  have hlin(a b:ℚ):(C a*x+C b:R).totalDegree≤2:=by
    exact deg_add_le (deg_const_mul_le a hx2) (by simp)
  have hquad(a b c:ℚ):(C a*x^2+C b*x+C c:R).totalDegree≤2:=by
    exact deg_add_le (deg_add_le (deg_const_mul_le a hpow2) (deg_const_mul_le b hx2)) (by simp)
  have mulpos(p:R)(hp:p.totalDegree≤2)(i:Fin 6):(p*wvar i).totalDegree≤3:=by
    exact (totalDegree_mul _ _).trans (Nat.add_le_add hp (hw i).le)
  have mulneg(p:R)(hp:p.totalDegree≤2)(i:Fin 6):(p*(-wvar i)).totalDegree≤3:=by
    exact (totalDegree_mul _ _).trans (Nat.add_le_add hp (hn i))
  have h1:(C 12*x^3:R).totalDegree≤3:=deg_const_mul_le 12 (by rw [hxi])
  have h2:(C 8*x^2:R).totalDegree≤3:=deg_const_mul_le 8 (by rw [hxi]; decide)
  have h3:(wvar 0).totalDegree≤3:=by rw [hw]; decide
  have h4:=mulpos _ (hlin 6 6) 1
  have h5:=mulneg _ (hquad 12 24 8) 2
  have h6:=mulpos _ (hlin 12 20) 3
  have h7:=mulneg _ (hquad 8 24 16) 4
  have h8:=mulpos _ (hquad 12 32 24) 5
  unfold remainder
  exact deg_add_le (deg_add_le (deg_add_le (deg_add_le (deg_add_le (deg_add_le (deg_add_le h1 h2) h3) h4) h5) h6) h7) h8

theorem top_degree : (C 4*x^4:R).totalDegree=4 := by
  have hform:(C 4*x^4:R)=monomial (Finsupp.single (Sum.inl (0:Fin 1)) 4) 4 := by
    rw [x,X_pow_eq_monomial]
    simp [MvPolynomial.C_mul_monomial]
  rw [hform]
  simp [totalDegree_monomial,show (4:ℚ)≠0 by decide,Finsupp.sum_single_index]

theorem exact_degree_four : ((iterate recurrence 3).2 0).totalDegree=4 := by
  rw [third_z_exact,totalDegree_add_eq_left_of_totalDegree_lt]
  · exact top_degree
  · rw [top_degree]
    exact remainder_degree.trans_lt (by decide)

#print axioms recurrence_real
#print axioms real_iterate
#print axioms witness_global_degree
#print axioms exact_degree_four
end RankFiveSharpFourDegree
