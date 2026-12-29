import RankFiveSharpThreeDegree
import RankFiveDimThreeAmbient
import RankFiveControls
import Mathlib.Tactic.LinearCombination

noncomputable section
namespace RankFiveSharpThreeWitness
open RankFiveAmbientRank RankFiveControls RankFivePlenaryDegree
open scoped BigOperators
abbrev V := Fin 5→ℚ

/-- e²=e+u, eu=u/2, u²=w1, u w1=w2/2, e w1=w3.
The following native bilinear multiplication is the complete table. -/
def prod (x y:V) : V :=
  ![x 0*y 0,
    x 0*y 0+(x 0*y 1+x 1*y 0)/2,
    x 1*y 1,
    (x 1*y 2+x 2*y 1)/2,
    x 0*y 2+x 2*y 0]

def m : Mul ℚ V where
  toFun x:=by
    refine {toFun:=prod x,map_add':=?_,map_smul':=?_}
    · intro y z; funext i; fin_cases i <;> simp [prod] <;> ring
    · intro c y; funext i; fin_cases i <;> simp [prod] <;> ring
  map_add':=by
    intro x y; apply LinearMap.ext; intro z; funext i
    fin_cases i <;> simp [prod,LinearMap.coe_mk,LinearMap.add_apply] <;> ring
  map_smul':=by
    intro c x; apply LinearMap.ext; intro y; funext i
    fin_cases i <;> simp [prod,LinearMap.coe_mk,LinearMap.smul_apply] <;> ring

theorem m_apply (x y:V) : m x y=prod x y := rfl
def wt : V→ₗ[ℚ] ℚ where
  toFun x:=x 0
  map_add' _ _:=rfl
  map_smul' _ _:=rfl

def b (i:Fin 5) : V:=fun j=>if j=i then 1 else 0

theorem generation : RankFiveDimThreeAmbient.Generated m (b 0) := by
  intro P he hp
  have h1:m (b 0) (b 0)-b 0=b 1 := by
    funext i; fin_cases i <;> norm_num [m_apply,prod,b,Pi.sub_apply]
  have h2:m (b 1) (b 1)=b 2 := by funext i; fin_cases i <;> norm_num [m_apply,prod,b]
  have h3:(2:ℚ) • m (b 1) (b 2)=b 3 := by
    funext i; fin_cases i <;> norm_num [m_apply,prod,b,Pi.smul_apply,smul_eq_mul]
  have h4:m (b 0) (b 2)=b 4 := by funext i; fin_cases i <;> norm_num [m_apply,prod,b]
  have hm1:b 1∈P:=h1▸P.sub_mem (hp _ he _ he) he
  have hm2:b 2∈P:=h2▸hp _ hm1 _ hm1
  have hm3:b 3∈P:=h3▸P.smul_mem _ (hp _ hm1 _ hm2)
  have hm4:b 4∈P:=h4▸hp _ he _ hm2
  apply top_unique
  intro x _
  have hh:(∑i:Fin 5,x i • b i)=x := by funext j; fin_cases j <;> simp [b,Fin.sum_univ_succ]
  rw [←hh]
  apply Submodule.sum_mem
  intro i _
  apply P.smul_mem
  fin_cases i <;> assumption

theorem rank_five : TrainAt m wt 4 := by
  let c:ℕ→ℚ:=fun i=>if i=3 then -(3/2) else if i=2 then 1/2 else 0
  refine ⟨c,?_⟩
  intro x
  funext i
  fin_cases i <;> simp [c,Finset.sum_range_succ,m_apply,pp_succ,prod,wt,
    Pi.add_apply,Pi.smul_apply,smul_eq_mul] <;> ring

theorem no_degree_four : ¬ TrainAt m wt 3 := by
  rintro ⟨c,h⟩
  let x:V:=![1,1,0,0,0]
  have h0:=congrFun (h x) 0
  have h1:=congrFun (h x) 1
  have h2:=congrFun (h x) 2
  have h4:=congrFun (h x) 4
  norm_num [x,b,Finset.sum_range_succ,m_apply,pp_succ,prod,wt,
    Pi.add_apply,Pi.smul_apply,smul_eq_mul,Matrix.vecHead,Matrix.vecTail] at h0 h1 h2 h4
  have hz:(1:ℚ)=0:=by linear_combination 4*h1-4*h0-4*h2+2*h4
  norm_num at hz

theorem exact_rank_five : IsLeast {r:ℕ|TrainAt m wt r} 4 := by
  refine ⟨rank_five,?_⟩
  intro r hr
  by_contra! hh
  have hle:r≤3:=by omega
  obtain ⟨n,hn⟩:=Nat.exists_eq_add_of_le hle
  have hpad:∀ k,TrainAt m wt (r+k):=by
    intro k
    induction k with
    | zero => simpa using hr
    | succ n ih => exact train_succ m wt ih
  exact no_degree_four (hn.symm ▸ hpad n)

def recurrence : Data ℚ 1 3 where
  ua _:=1
  uE _ _:=1
  wd _:=0
  wC _ _:=0
  wμ i _ _:=if i=2 then 1 else 0
  wB i j:=if i=0 ∧ j=2 then 2 else 0
  wA i _ j:=if i=1 ∧ j=2 then 1 else 0
  Bguard i j h:=by fin_cases i <;> fin_cases j <;> simp_all
  Aguard i u j h:=by fin_cases i <;> fin_cases j <;> simp_all

def encode (u:Fin 1→ℚ) (w:Fin 3→ℚ) : V:=![1,u 0,w 2,w 1,w 0]

theorem recurrence_real (u:Fin 1→ℚ) (w:Fin 3→ℚ) :
    let y:=stepVal recurrence (u,w)
    m (encode u w) (encode u w)=encode y.1 y.2 := by
  funext i
  fin_cases i <;> simp [recurrence,stepVal,encode,m_apply,prod,Fin.sum_univ_succ] <;> ring

theorem actual_degree_three :
    ((iterate recurrence 2).2 1).totalDegree=3 := by
  let x:P ℚ 1 3:=MvPolynomial.X (Sum.inl (0:Fin 1))
  have hh:(iterate recurrence 2).2 1=x^3+x^2 := by
    simp [iterate,step,initial,recurrence,Fin.sum_univ_succ,x] <;> ring
  rw [hh,MvPolynomial.totalDegree_add_eq_left_of_totalDegree_lt]
  · simp [x,MvPolynomial.totalDegree_X_pow]
  · simp [x,MvPolynomial.totalDegree_X_pow]

#print axioms generation
#print axioms exact_rank_five
#print axioms recurrence_real
#print axioms actual_degree_three
end RankFiveSharpThreeWitness
