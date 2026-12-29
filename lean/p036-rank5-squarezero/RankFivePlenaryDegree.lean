import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Lean.Elab.Tactic.Omega

noncomputable section
namespace RankFivePlenaryDegree
open MvPolynomial
open scoped BigOperators
variable {K:Type*} [Field K]

/-- Order W coordinates by the ascending invariant flag. Row i of B
can involve W_j for i≤j, while A(u) can involve only i<j. In this
orientation degree(W_i) ≤ n+1-i, i.e. reverse canonical order. -/
structure Data (K:Type*) [Field K] (m n:ℕ) where
  ua : Fin m→K
  uE : Fin m→Fin m→K
  wd : Fin n→K
  wC : Fin n→Fin m→K
  wμ : Fin n→Fin m→Fin m→K
  wB : Fin n→Fin n→K
  wA : Fin n→Fin m→Fin n→K
  Bguard : ∀i j, j<i → wB i j=0
  Aguard : ∀i u j, j≤i → wA i u j=0

variable {m n:ℕ}
abbrev P (K:Type*) [Field K] (m n:ℕ):=MvPolynomial (Fin m⊕Fin n) K
abbrev State (K:Type*) [Field K] (m n:ℕ):=(Fin m→P K m n)×(Fin n→P K m n)

def step (d:Data K m n) (x:State K m n) : State K m n :=
  (fun i=>C (d.ua i)+∑j,C (d.uE i j)*x.1 j,
   fun i=>C (d.wd i)+
     (∑j,C (d.wC i j)*x.1 j)+
     (∑j,∑k,C (d.wμ i j k)*x.1 j*x.1 k)+
     (∑j,C (d.wB i j)*x.2 j)+
     (∑u,∑j,C (d.wA i u j)*x.1 u*x.2 j))

def initial : State K m n :=
  (fun i=>X (Sum.inl i),fun j=>X (Sum.inr j))

def iterate (d:Data K m n) : ℕ→State K m n
  | 0=>initial
  | k+1=>step d (iterate d k)

def Bounded (s:State K m n) : Prop :=
  (∀i,(s.1 i).totalDegree≤1) ∧
  (∀i,(s.2 i).totalDegree≤n+1-i.val)

theorem deg_add_le {σ:Type*} {p q:MvPolynomial σ K} {d:ℕ}
    (hp:p.totalDegree≤d) (hq:q.totalDegree≤d) : (p+q).totalDegree≤d :=
  (totalDegree_add p q).trans (max_le hp hq)

theorem deg_const_mul_le {σ:Type*} (c:K) {p:MvPolynomial σ K} {d:ℕ}
    (h:p.totalDegree≤d) : (C c*p).totalDegree≤d := by
  have hh:=totalDegree_mul (C c) p
  simpa using hh.trans (by simpa using h)

theorem deg_const_two_mul_le {σ:Type*} (c:K) {p q:MvPolynomial σ K} {a b:ℕ}
    (hp:p.totalDegree≤a) (hq:q.totalDegree≤b) : (C c*p*q).totalDegree≤a+b := by
  exact (totalDegree_mul _ _).trans (Nat.add_le_add (deg_const_mul_le c hp) hq)

theorem initial_bounded : Bounded (initial : State K m n) := by
  constructor
  · intro i; simp [initial,totalDegree_X]
  · intro i; simp [initial,totalDegree_X]; omega

theorem step_bounded (d:Data K m n) (s:State K m n) (h:Bounded s) :
    Bounded (step d s) := by
  obtain ⟨hu,hw⟩:=h
  constructor
  · intro i
    change (C (d.ua i)+∑j,C (d.uE i j)*s.1 j).totalDegree≤1
    apply deg_add_le (by simp)
    apply totalDegree_finsetSum_le
    intro j _
    exact deg_const_mul_le _ (hu j)
  · intro i
    let cap:=n+1-i.val
    have hc:2≤cap := by dsimp [cap]; omega
    have hc1:1≤cap:=by omega
    have h0:(C (d.wd i):P K m n).totalDegree≤cap:=by simp
    have h1:(∑j,C (d.wC i j)*s.1 j).totalDegree≤cap:=by
      apply totalDegree_finsetSum_le
      intro j _
      exact deg_const_mul_le _ ((hu j).trans hc1)
    have h2:(∑j,∑k,C (d.wμ i j k)*s.1 j*s.1 k).totalDegree≤cap:=by
      apply totalDegree_finsetSum_le
      intro j _
      apply totalDegree_finsetSum_le
      intro k _
      exact (deg_const_two_mul_le _ (hu j) (hu k)).trans hc
    have h3:(∑j,C (d.wB i j)*s.2 j).totalDegree≤cap:=by
      apply totalDegree_finsetSum_le
      intro j _
      by_cases hj:j<i
      · simp [d.Bguard i j hj]
      · apply deg_const_mul_le
        exact (hw j).trans (by dsimp [cap]; omega)
    have h4:(∑u,∑j,C (d.wA i u j)*s.1 u*s.2 j).totalDegree≤cap:=by
      apply totalDegree_finsetSum_le
      intro u _
      apply totalDegree_finsetSum_le
      intro j _
      by_cases hj:j≤i
      · simp [d.Aguard i u j hj]
      · exact (deg_const_two_mul_le _ (hu u) (hw j)).trans (by dsimp [cap]; omega)
    exact deg_add_le (deg_add_le (deg_add_le (deg_add_le h0 h1) h2) h3) h4

theorem iterate_bounded (d:Data K m n) (k:ℕ) : Bounded (iterate d k) := by
  induction k with
  | zero => exact initial_bounded
  | succ k ih => exact step_bounded d _ ih

/-- All plenary polynomial coordinates, at every iterate, admit the
uniform bound n+1, including n=0 (affine degree at most one). -/
theorem iterate_global_bound (d:Data K m n) (k:ℕ) :
    (∀i,((iterate d k).1 i).totalDegree≤n+1) ∧
    (∀j,((iterate d k).2 j).totalDegree≤n+1) := by
  obtain ⟨hu,hw⟩:=iterate_bounded d k
  exact ⟨fun i=>(hu i).trans (by omega),fun j=>(hw j).trans (by omega)⟩

def evalState (u:Fin m→K) (w:Fin n→K) (s:State K m n) :
    (Fin m→K)×(Fin n→K) :=
  (fun i=>eval (Sum.elim u w) (s.1 i),fun j=>eval (Sum.elim u w) (s.2 j))
def stepVal (d:Data K m n) (s:(Fin m→K)×(Fin n→K)) :
    (Fin m→K)×(Fin n→K) :=
  (fun i=>d.ua i+∑j,d.uE i j*s.1 j,
   fun i=>d.wd i+(∑j,d.wC i j*s.1 j)+
     (∑j,∑k,d.wμ i j k*s.1 j*s.1 k)+(∑j,d.wB i j*s.2 j)+
     (∑u,∑j,d.wA i u j*s.1 u*s.2 j))
theorem eval_step (d:Data K m n) (u:Fin m→K) (w:Fin n→K) (s:State K m n) :
    evalState u w (step d s)=stepVal d (evalState u w s) := by
  ext i <;> simp [evalState,step,stepVal,map_add,map_sum,map_mul]

theorem eval_iterate (d:Data K m n) (u:Fin m→K) (w:Fin n→K) (k:ℕ) :
    evalState u w (iterate d k)=(stepVal d)^[k] (u,w) := by
  induction k with
  | zero => ext i <;> simp [iterate,initial,evalState]
  | succ k ih => rw [iterate,eval_step,ih,Function.iterate_succ_apply']

#print axioms iterate_bounded
#print axioms iterate_global_bound
#print axioms eval_iterate
end RankFivePlenaryDegree
