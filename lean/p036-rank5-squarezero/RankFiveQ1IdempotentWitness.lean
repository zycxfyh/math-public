import RankFiveQ1MinUniversalDegree
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

noncomputable section
namespace RankFiveQ1IdempotentWitness
open RankFiveAmbientRank RankFiveQ1AmbientDegree
open scoped BigOperators
abbrev V:=Fin 4→ℚ

/-- p,n,w1,w2; p is a genuine idempotent, while E=p+n generates. -/
def prod(x y:V):V:=![x 0*y 0,x 0*y 1+x 1*y 0,
  (x 0*y 2+x 2*y 0)/2+x 1*y 1,
  (x 0*y 3+x 3*y 0)/2+x 1*y 2+x 2*y 1]

theorem right_add(x y z:V):prod x (y+z)=prod x y+prod x z:=by
  funext i;fin_cases i <;> simp [prod,Pi.add_apply] <;> ring
theorem right_smul(c:ℚ)(x y:V):prod x (c • y)=c • prod x y:=by
  funext i;fin_cases i <;> simp [prod,Pi.smul_apply,smul_eq_mul] <;> ring
theorem left_add(x y z:V):prod (x+y) z=prod x z+prod y z:=by
  funext i;fin_cases i <;> simp [prod,Pi.add_apply] <;> ring
theorem left_smul(c:ℚ)(x y:V):prod (c • x) y=c • prod x y:=by
  funext i;fin_cases i <;> simp [prod,Pi.smul_apply,smul_eq_mul] <;> ring

def m:Mul ℚ V where
  toFun x:={toFun:=prod x,map_add':=right_add x,map_smul':=fun c y=>right_smul c x y}
  map_add':=by intro x y;apply LinearMap.ext;intro z;exact left_add x y z
  map_smul':=by intro c x;apply LinearMap.ext;intro y;exact left_smul c x y

theorem m_apply(x y:V):m x y=prod x y:=rfl
def wt:V→ₗ[ℚ]ℚ where
  toFun x:=x 0
  map_add' _ _:=rfl
  map_smul' _ _:=rfl
def b(i:Fin 4):V:=fun j=>if j=i then 1 else 0
def E:V:=b 0+b 1
def N:V:=b 1
def p:V:=b 0

theorem idempotent:wt p=1 ∧ m p p=p:=by
  constructor
  · norm_num [wt,p,b]
  · funext i;fin_cases i <;> norm_num [m_apply,prod,p,b]

theorem generation:RankFiveDimThreeAmbient.Generated m E:=by
  intro P he hp
  let g:=b 1+b 2
  let h:=b 2+(2:ℚ) • b 3
  have hgE:m E E-E=g:=by
    funext i;fin_cases i <;> norm_num [m_apply,prod,E,g,b,Pi.add_apply,Pi.sub_apply]
  have hhG:m g g=h:=by
    funext i;fin_cases i <;> norm_num [m_apply,prod,g,h,b,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  have hb3:m g h=b 3:=by
    funext i;fin_cases i <;> norm_num [m_apply,prod,g,h,b,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  have hg:g∈P:=hgE▸P.sub_mem (hp _ he _ he) he
  have hh:h∈P:=hhG▸hp _ hg _ hg
  have hm3:b 3∈P:=hb3▸hp _ hg _ hh
  have h2:h-(2:ℚ) • b 3=b 2:=by dsimp [h];abel
  have hm2:b 2∈P:=h2▸P.sub_mem hh (P.smul_mem _ hm3)
  have h1:g-b 2=b 1:=by dsimp [g];abel
  have hm1:b 1∈P:=h1▸P.sub_mem hg hm2
  have h0:E-b 1=b 0:=by dsimp [E];abel
  have hm0:b 0∈P:=h0▸P.sub_mem he hm1
  apply top_unique
  intro x _
  have hx:(∑i:Fin 4,x i • b i)=x:=by funext j;fin_cases j <;> simp [b]
  rw [←hx]
  apply Submodule.sum_mem
  intro i _
  apply P.smul_mem
  fin_cases i <;> assumption

/-- The actual homogeneous degree-five identity, including weight zero. -/
theorem rank_five:TrainAt m wt 4:=by
  let c:ℕ→ℚ:=fun i=>if i=3 then -3 else if i=2 then 13/4 else if i=1 then -(3/2) else 1/4
  refine ⟨c,?_⟩
  intro x
  funext i
  fin_cases i <;> simp [c,Finset.sum_range_succ,m_apply,pp_succ,prod,wt,
    Pi.add_apply,Pi.smul_apply,smul_eq_mul,Matrix.vecHead,Matrix.vecTail] <;> ring

theorem no_degree_four:¬TrainAt m wt 3:=by
  rintro ⟨c,h⟩
  have h0:=congrFun (h E) 0
  have h1:=congrFun (h E) 1
  have h2:=congrFun (h E) 2
  have h3:=congrFun (h E) 3
  norm_num [E,b,Finset.sum_range_succ,m_apply,pp_succ,prod,wt,Pi.add_apply,
    Pi.smul_apply,smul_eq_mul,Matrix.vecHead,Matrix.vecTail] at h0 h1 h2 h3
  linarith

theorem exact_rank_five:IsLeast {r:ℕ|TrainAt m wt r} 4:=by
  refine ⟨rank_five,?_⟩
  intro r hr
  by_contra! hh
  obtain ⟨n,hn⟩:=Nat.exists_eq_add_of_le (show r≤3 by omega)
  have hpad:∀k,TrainAt m wt (r+k):=by
    intro k;induction k with
    | zero=>simpa using hr
    | succ k ih=>exact train_succ m wt ih
  exact no_degree_four (hn.symm ▸ hpad n)

def secondAmbient:V→ₗ[ℚ]ℚ where
  toFun x:=x 1
  map_add' _ _:=rfl
  map_smul' _ _:=rfl
def Sflat:Submodule ℚ V:=LinearMap.ker wt ⊓ LinearMap.ker secondAmbient
theorem mem_flat(x:V):x∈Sflat↔x 0=0 ∧ x 1=0:=Iff.rfl

theorem witness_conditions:RankFiveOriginal.Conditions m wt E N Sflat:=by
  refine ⟨?_,?_,?_,?_,?_,?_,generation,⟨4,le_rfl,rank_five⟩⟩
  · refine ⟨?_,?_,?_,?_,?_⟩
    · norm_num [wt,E,b,Pi.add_apply]
    · norm_num [wt,N,b]
    · exact inf_le_left
    · intro h
      have hh:=(mem_flat N).mp h
      norm_num [N,b] at hh
    · apply le_antisymm
      · apply sup_le
        · apply Submodule.span_le.mpr;intro x hx
          rw [Set.mem_singleton_iff] at hx;subst x
          change wt N=0
          norm_num [wt,N,b]
        · exact inf_le_left
      · intro x hx
        have hx0:x 0=0:=hx
        let w:=x-x 1 • N
        have hw:w∈Sflat:=(mem_flat w).mpr (by
          constructor <;> simp [w,N,b,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,hx0])
        exact Submodule.mem_sup.mpr ⟨x 1 • N,Submodule.mem_span_singleton.mpr ⟨x 1,rfl⟩,w,hw,by dsimp [w];abel⟩
  · intro x y;funext i;fin_cases i <;> simp [m_apply,prod] <;> ring
  · intro x y;rfl
  · intro x hx
    obtain ⟨h0,h1⟩:=(mem_flat x).mp hx
    exact (mem_flat _).mpr (by constructor <;> simp [m_apply,prod,E,b,h0,h1,Pi.add_apply])
  · intro x hx y hy
    have h0:x 0=0:=hx
    have h1:y 0=0:=hy
    exact (mem_flat _).mpr (by constructor <;> simp [m_apply,prod,h0,h1])
  · intro x hx y hy
    obtain ⟨hx0,hx1⟩:=(mem_flat x).mp hx
    obtain ⟨hy0,hy1⟩:=(mem_flat y).mp hy
    funext i;fin_cases i <;> simp [m_apply,prod,hx0,hx1,hy0,hy1]

/-- actual cubic on an affine line through the actual generator E. -/
theorem actual_line(t:ℚ):(ambientPlenary m (E+t • N) 2) 3=4*(1+t)^3:=by
  simp [ambientPlenary,m_apply,prod,E,N,b,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    Matrix.vecHead,Matrix.vecTail] <;> ring

#print axioms idempotent
#print axioms witness_conditions
#print axioms exact_rank_five
#print axioms actual_line
end RankFiveQ1IdempotentWitness