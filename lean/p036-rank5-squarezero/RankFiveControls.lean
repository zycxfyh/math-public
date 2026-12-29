import RankFiveAmbientRank
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace RankFiveControls
variable {K : Type*} [Field K]

abbrev V := Fin 5→K

/-- Order e,n,p,q,r. These are explicit nonassociative products, not
an instance of an associative ring. All omitted products are zero. -/
def posMul (x y : V (K:=K)) : V (K:=K) := fun i=>
  if i=0 then x 0*y 0 else
  if i=1 then x 0*y 0 else
  if i=2 then x 0*y 1+x 1*y 0 else
  if i=3 then x 0*y 2+x 2*y 0 else
    x 1*y 1

/-- Original A5(0), Piontkovski–Zitan Theorem 5.4. -/
def negMul (x y : V (K:=K)) : V (K:=K) := fun i=>
  if i=0 then x 0*y 0 else
  if i=1 then x 0*y 0 else
  if i=2 then x 0*y 1+x 1*y 0+x 1*y 3+x 3*y 1 else
  if i=3 then x 0*y 2+x 2*y 0-(x 1*y 4+x 4*y 1) else
    x 0*y 3+x 3*y 0

/-- Index j means the actual principal power x^(j+1). -/
def principal (m : V (K:=K)→V (K:=K)→V (K:=K)) (x : V (K:=K)) :
    ℕ→V (K:=K)
  | 0 => x
  | j+1 => m x (principal m x j)

def basis (a : Fin 5) : V (K:=K) := fun i=>if i=a then 1 else 0
abbrev e : V (K:=K) := basis 0
abbrev n : V (K:=K) := basis 1
abbrev p : V (K:=K) := basis 2
abbrev q : V (K:=K) := basis 3
abbrev r : V (K:=K) := basis 4

theorem pos_comm (x y : V (K:=K)) : posMul x y=posMul y x := by
  funext i
  fin_cases i <;> simp [posMul] <;> ring

theorem neg_comm (x y : V (K:=K)) : negMul x y=negMul y x := by
  funext i
  fin_cases i <;> simp [negMul] <;> ring

theorem pos_baric (x y : V (K:=K)) : posMul x y 0=x 0*y 0 := by simp [posMul]
theorem neg_baric (x y : V (K:=K)) : negMul x y 0=x 0*y 0 := by simp [negMul]

/-- Universal exact degree-five identity, including weight zero. -/
theorem pos_rank5_identity (x : V (K:=K)) :
    principal posMul x 4=x 0 • principal posMul x 3 := by
  funext i
  fin_cases i <;> simp [principal,posMul,Pi.smul_apply,smul_eq_mul] <;> ring

/-- A5(0) instead has the universal degree-six identity. -/
theorem neg_rank6_identity (x : V (K:=K)) :
    principal negMul x 5=x 0 • principal negMul x 4 := by
  funext i
  fin_cases i <;> simp [principal,negMul,Pi.smul_apply,smul_eq_mul] <;> ring

/-- The highest coordinate gives independent first four principal powers
at (e (K:=K)). Thus no monic train identity of degree ≤4 can hold (a lower-degree
identity can be multiplied by more copies of (e (K:=K)) to reach degree four). -/
theorem pos_no_degree4 (a b c : K) :
    principal posMul (e (K:=K)) 3 + a • principal posMul (e (K:=K)) 2 +
      b • principal posMul (e (K:=K)) 1+c • (e (K:=K))≠0 := by
  intro h
  have he := congrArg (fun z : V (K:=K)=>z 3) h
  norm_num [principal,posMul,basis,Pi.add_apply,Pi.zero_apply,Pi.smul_apply,smul_eq_mul] at he

/-- At (e (K:=K)), the (r (K:=K))-coordinate in (e (K:=K))^5 newly appears; degree five impossible
for A5(0), and lower-degree identities likewise impossible. -/
theorem neg_no_degree5 (a b c d : K) :
    principal negMul (e (K:=K)) 4+a • principal negMul (e (K:=K)) 3+b • principal negMul (e (K:=K)) 2+
      c • principal negMul (e (K:=K)) 1+d • (e (K:=K))≠0 := by
  intro h
  have he := congrArg (fun z : V (K:=K)=>z 4) h
  norm_num [principal,negMul,basis,Pi.add_apply,Pi.zero_apply,Pi.smul_apply,smul_eq_mul] at he

/-- Non-principal (n (K:=K))² is necessary to generate the last basis direction
in the new positive example. These exact equations witness monogenicity. -/
theorem pos_generation :
    posMul (e (K:=K)) (e (K:=K))-(e (K:=K))=(n (K:=K)) ∧ posMul (e (K:=K)) (n (K:=K))=(p (K:=K)) ∧ posMul (e (K:=K)) (p (K:=K))=(q (K:=K)) ∧ posMul (n (K:=K)) (n (K:=K))=(r (K:=K)) := by
  refine ⟨?_,?_,?_,?_⟩ <;> funext i <;> fin_cases i <;>
    norm_num [posMul,basis,Pi.sub_apply]

theorem neg_generation :
    negMul (e (K:=K)) (e (K:=K))-(e (K:=K))=(n (K:=K)) ∧ negMul (e (K:=K)) (n (K:=K))=(p (K:=K)) ∧ negMul (e (K:=K)) (p (K:=K))=(q (K:=K)) ∧ negMul (e (K:=K)) (q (K:=K))=(r (K:=K)) := by
  refine ⟨?_,?_,?_,?_⟩ <;> funext i <;> fin_cases i <;>
    norm_num [negMul,basis,Pi.sub_apply]

/-- Actual genetic obstruction in A5(0), from the source's Lemma 3.1:
a product with a weight-zero left factor has a nonzero fixed point. -/
theorem neg_nongenetic_witness : negMul (n (K:=K)) (negMul (e (K:=K)) (p (K:=K)))=(p (K:=K)) ∧ (p (K:=K))≠(0 : V (K:=K)) := by
  constructor
  · funext i
    fin_cases i <;> norm_num [negMul,basis]
  · intro h
    have he := congrArg (fun z : V (K:=K)=>z 2) h
    norm_num [basis,Pi.zero_apply] at he

/-- Stronger-scope control: the same rank-five generator but B((q (K:=K)))=(q (K:=K)),
so multiplication by (e (K:=K)) on W is genuinely NOT cube-nilpotent. -/
def noncubeMul (x y : V (K:=K)) : V (K:=K) := fun i =>
  if i=0 then x 0*y 0 else
  if i=1 then x 0*y 0 else
  if i=2 then x 0*y 1+x 1*y 0 else
  if i=3 then x 0*y 2+x 2*y 0+x 0*y 3+x 3*y 0 else
    x 1*y 1

theorem noncube_rank5_identity (x : V (K:=K)) :
    principal noncubeMul x 4-(2*x 0) • principal noncubeMul x 3+
      (x 0)^2 • principal noncubeMul x 2=0 := by
  funext i
  fin_cases i <;> simp [principal,noncubeMul,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,Pi.add_apply] <;> ring

theorem noncube_no_degree4 (a b c : K) :
    principal noncubeMul (e (K:=K)) 3+a • principal noncubeMul (e (K:=K)) 2+
      b • principal noncubeMul (e (K:=K)) 1+c • (e (K:=K))≠0 := by
  intro h
  have hh:=congrArg (fun z : V (K:=K)=>z 3) h
  norm_num [principal,noncubeMul,basis,Pi.add_apply,Pi.zero_apply,Pi.smul_apply,smul_eq_mul] at hh

theorem noncube_generation :
    noncubeMul (e (K:=K)) (e (K:=K))-(e (K:=K))=(n (K:=K)) ∧ noncubeMul (e (K:=K)) (n (K:=K))=(p (K:=K)) ∧ noncubeMul (e (K:=K)) (p (K:=K))=(q (K:=K)) ∧ noncubeMul (n (K:=K)) (n (K:=K))=(r (K:=K)) := by
  refine ⟨?_,?_,?_,?_⟩ <;> funext i <;> fin_cases i <;> norm_num [noncubeMul,basis,Pi.sub_apply]

theorem noncube_B3_witness : noncubeMul (e (K:=K)) (noncubeMul (e (K:=K)) (noncubeMul (e (K:=K)) (q (K:=K))))=(q (K:=K)) ∧ (q (K:=K))≠(0 : V (K:=K)) := by
  constructor
  · funext i
    fin_cases i <;> norm_num [noncubeMul,basis]
  · intro h
    have hh:=congrArg (fun z : V (K:=K)=>z 3) h
    norm_num [basis,Pi.zero_apply] at hh

#print axioms noncube_rank5_identity
#print axioms noncube_no_degree4
#print axioms noncube_generation
#print axioms noncube_B3_witness
#print axioms pos_rank5_identity
#print axioms neg_rank6_identity
#print axioms pos_no_degree4
#print axioms neg_no_degree5
#print axioms pos_generation
#print axioms neg_generation
#print axioms neg_nongenetic_witness
end RankFiveControls
