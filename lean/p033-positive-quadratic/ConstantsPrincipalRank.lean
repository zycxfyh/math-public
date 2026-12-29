import ConstantsStableDegree
import PrincipalHomogeneousBridge

/-! Candidate: principal degree constraints in the broader nonnegative
constant/zero class. Unlike the no-constant case, principal degrees need
not be monotone. The argument uses attained coordinate maxima. -/
namespace PositiveQuadratic.ConstantsCandidate
open MvPolynomial
universe u
variable {ι : Type u} [Fintype ι] [DecidableEq ι]

namespace RawSystem
variable (F : RawSystem (ι := ι))

noncomputable def principalStep (P : ι→Poly ι) (i : ι) : Poly ι :=
  F.constant i+
    (∑ j∈F.S.L i,C (F.l i j/2)*(P j+X j))+
    (∑ p∈F.S.Q i,C (F.q i p/2)*(P p.1*X p.2+X p.1*P p.2))

noncomputable def principalPoly : ℕ→ι→Poly ι
  | 0 => X
  | k+1 => F.principalStep (principalPoly k)

private theorem const_mul_degree' (a : ℚ≥0) (ha:a≠0) (p : Poly ι) :
    (C a*p).totalDegree=p.totalDegree := by
  by_cases hp:p=0
  · simp [hp]
  · rw [totalDegree_mul_of_isDomain (by simpa using ha) hp,totalDegree_C,zero_add]

theorem principalStep_formula (P:ι→Poly ι) (i:ι) :
    (F.principalStep P i).totalDegree =
    max ((F.S.L i).sup (fun j=>(P j+X j).totalDegree))
      ((F.S.Q i).sup (fun p=>(P p.1*X p.2+X p.1*P p.2).totalDegree)) := by
  rw [principalStep,degree_add_no_cancel nnrat_zero_sum_free,
    degree_add_no_cancel nnrat_zero_sum_free,F.constant_degree,zero_max,
    degree_sum_no_cancel nnrat_zero_sum_free,degree_sum_no_cancel nnrat_zero_sum_free]
  congr 1
  · apply Finset.sup_congr rfl
    intro j hj
    exact const_mul_degree' _ (div_ne_zero (F.lne i j hj) (by norm_num)) _
  · apply Finset.sup_congr rfl
    intro p hp
    exact const_mul_degree' _ (div_ne_zero (F.qne i p hp) (by norm_num)) _

theorem principal_step_linear (P:ι→Poly ι) {i j:ι} (hj:j∈F.S.L i) :
    (P j).totalDegree≤(F.principalStep P i).totalDegree := by
  rw [F.principalStep_formula]
  have h : (P j).totalDegree≤(P j+X j).totalDegree := by
    rw [degree_add_no_cancel nnrat_zero_sum_free]
    exact le_max_left _ _
  exact h.trans ((Finset.le_sup (f:=fun j=>(P j+X j).totalDegree) hj).trans (le_max_left _ _))

theorem principal_step_quad_left (P:ι→Poly ι) {i:ι} {p:ι×ι}
    (hp:p∈F.S.Q i) (hn:P p.1≠0) :
    1+(P p.1).totalDegree≤(F.principalStep P i).totalDegree := by
  rw [F.principalStep_formula]
  have h : 1+(P p.1).totalDegree≤(P p.1*X p.2+X p.1*P p.2).totalDegree := by
    rw [degree_add_no_cancel nnrat_zero_sum_free,
      totalDegree_mul_of_isDomain hn (X_ne_zero p.2),totalDegree_X,add_comm 1]
    exact le_max_left _ _
  exact h.trans ((Finset.le_sup (f:=fun p=>(P p.1*X p.2+X p.1*P p.2).totalDegree) hp).trans
    (le_max_right _ _))

theorem principal_step_quad_right (P:ι→Poly ι) {i:ι} {p:ι×ι}
    (hp:p∈F.S.Q i) (hn:P p.2≠0) :
    1+(P p.2).totalDegree≤(F.principalStep P i).totalDegree := by
  rw [F.principalStep_formula]
  have h : 1+(P p.2).totalDegree≤(P p.1*X p.2+X p.1*P p.2).totalDegree := by
    rw [degree_add_no_cancel nnrat_zero_sum_free,
      totalDegree_mul_of_isDomain (X_ne_zero p.1) hn,totalDegree_X]
    exact le_max_right _ _
  exact h.trans ((Finset.le_sup (f:=fun p=>(P p.1*X p.2+X p.1*P p.2).totalDegree) hp).trans
    (le_max_right _ _))

theorem principal_degrees_le_succ (k:ℕ) (i:ι) :
    (F.principalPoly k i).totalDegree≤k+1 := by
  induction k generalizing i with
  | zero => simp [principalPoly,totalDegree_X]
  | succ k ih =>
    rw [principalPoly,F.principalStep_formula]
    apply max_le
    · apply Finset.sup_le
      intro j hj
      rw [degree_add_no_cancel nnrat_zero_sum_free,totalDegree_X]
      exact max_le ((ih j).trans (by omega)) (by omega)
    · apply Finset.sup_le
      intro p hp
      rw [degree_add_no_cancel nnrat_zero_sum_free]
      have h1:=totalDegree_mul (F.principalPoly k p.1) (X p.2 : Poly ι)
      have h2:=totalDegree_mul (X p.1 : Poly ι) (F.principalPoly k p.2)
      rw [totalDegree_X] at h1 h2
      have h3:=ih p.1
      have h4:=ih p.2
      omega

/-- Bounded principal degrees produce positive integer weights for all
raw monomials, whether or not their factors eventually die in plenary
iteration. The maxima are attained, not assumed to be monotone. -/
theorem weights_of_principal_bound (M:ℕ)
    (hM:∀ k i,(F.principalPoly k i).totalDegree≤M) :
    ∃ w:ι→ℕ,(∀ i,1≤w i) ∧ (∀ i,w i≤2^(M-1)) ∧
       (∀ i j,j∈F.S.L i→w j≤w i) ∧
       (∀ i p,p∈F.S.Q i→w p.1+w p.2≤w i) := by
  let b (i:ι) := sSup (Set.range (fun k=>(F.principalPoly k i).totalDegree))
  have hb (i:ι) : BddAbove (Set.range (fun k=>(F.principalPoly k i).totalDegree)) :=
    ⟨M,by rintro _ ⟨k,rfl⟩;exact hM k i⟩
  have hle (k:ℕ) (i:ι) : (F.principalPoly k i).totalDegree≤b i :=
    le_csSup (hb i) ⟨k,rfl⟩
  have hatt (i:ι) : ∃k,(F.principalPoly k i).totalDegree=b i :=
    Nat.sSup_mem (Set.range_nonempty _) (hb i)
  have hpos (i:ι) : 1≤b i := by simpa [principalPoly,totalDegree_X] using hle 0 i
  have hmax (i:ι) : b i≤M := by obtain ⟨k,hk⟩:=hatt i;rw [←hk];exact hM k i
  have hL (i j:ι) (hj:j∈F.S.L i) : b j≤b i := by
    obtain ⟨k,hk⟩:=hatt j
    rw [←hk]
    exact (F.principal_step_linear _ hj).trans (hle (k+1) i)
  have hQ1 (i:ι) (p:ι×ι) (hp:p∈F.S.Q i) : 1+b p.1≤b i := by
    obtain ⟨k,hk⟩:=hatt p.1
    have hn : F.principalPoly k p.1≠0 := by
      intro hz; rw [hz,totalDegree_zero] at hk
      have h:=hpos p.1
      omega
    rw [←hk]
    exact (F.principal_step_quad_left _ hp hn).trans (hle (k+1) i)
  have hQ2 (i:ι) (p:ι×ι) (hp:p∈F.S.Q i) : 1+b p.2≤b i := by
    obtain ⟨k,hk⟩:=hatt p.2
    have hn : F.principalPoly k p.2≠0 := by
      intro hz; rw [hz,totalDegree_zero] at hk
      have h:=hpos p.2
      omega
    rw [←hk]
    exact (F.principal_step_quad_right _ hp hn).trans (hle (k+1) i)
  let w (i:ι) : ℕ := 2^(b i-1)
  refine ⟨w,fun _=>Nat.one_le_pow _ _ (by decide),
    fun i=>Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_right (hmax i) 1),?_,?_⟩
  · intro i j hj
    exact Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_right (hL i j hj) 1)
  · intro i p hp
    have h1:=hQ1 i p hp
    have h2:=hQ2 i p hp
    have h3:=hpos p.1
    have h4:=hpos p.2
    let e := max (b p.1-1) (b p.2-1)
    have he:e+1≤b i-1 := by dsimp [e]; omega
    change 2^(b p.1-1)+2^(b p.2-1)≤2^(b i-1)
    calc
      _≤2^e+2^e:=add_le_add
         (Nat.pow_le_pow_right (by decide) (le_max_left _ _))
         (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
      _=2^(e+1):=by rw [pow_succ];omega
      _≤_:=Nat.pow_le_pow_right (by decide) he

theorem plenary_weight_bound (w:ι→ℕ) (hw:∀ i,1≤w i)
    (hL:∀ i j,j∈F.S.L i→w j≤w i)
    (hQ:∀ i p,p∈F.S.Q i→w p.1+w p.2≤w i) :
    ∀ k i,(F.coordinates k i).totalDegree≤w i := by
  intro k
  induction k with
  | zero => intro i; simpa [coordinates,totalDegree_X] using hw i
  | succ k ih =>
    intro i
    rw [coordinates,step,degree_add_no_cancel nnrat_zero_sum_free,
      degree_add_no_cancel nnrat_zero_sum_free,F.constant_degree,zero_max,
      degree_sum_no_cancel nnrat_zero_sum_free,degree_sum_no_cancel nnrat_zero_sum_free]
    apply max_le
    · apply Finset.sup_le
      intro j hj
      rw [const_mul_degree' _ (F.lne i j hj)]
      exact (ih j).trans (hL i j hj)
    · apply Finset.sup_le
      intro p hp
      rw [const_mul_degree' _ (F.qne i p hp)]
      exact (totalDegree_mul _ _).trans ((add_le_add (ih p.1) (ih p.2)).trans (hQ i p hp))

theorem combined_bound_from_principal_polynomials (M:ℕ)
    (hM:∀ k i,(F.principalPoly k i).totalDegree≤M) :
    ∀ k i,(F.coordinates k i).totalDegree≤2^(min (Fintype.card ι-1) (M-1)) := by
  obtain ⟨w,hw,hwM,hL,hQ⟩:=F.weights_of_principal_bound M hM
  have hr (k:ℕ) (i:ι) := (F.plenary_weight_bound w hw hL hQ k i).trans (hwM i)
  have hd:=F.bounded_dimension_upper ⟨2^(M-1),hr⟩
  intro k i
  by_cases h:Fintype.card ι-1≤M-1
  · rw [min_eq_left h];exact hd k i
  · rw [min_eq_right (by omega)];exact hr k i


/-- Adding a linear self-loop at each vertex is just a nonemptiness
completion for the existing Support API. It changes no reachability
between vertices and no quadratic edges. -/
def completedRawSupport : Support (ι := ι) where
  L i := insert i (F.S.L i)
  Q := F.S.Q
  nonempty i := Or.inl ⟨i,Finset.mem_insert_self _ _⟩

theorem principal_bounded_iff_raw_noQuadraticCycle :
    (∃ B, ∀ k i,(F.principalPoly k i).totalDegree≤B) ↔
      F.completedRawSupport.noQuadraticCycle := by
  constructor
  · rintro ⟨M,hM⟩
    obtain ⟨w,hw,_,hL,hQ⟩:=F.weights_of_principal_bound M hM
    apply F.completedRawSupport.noQuadraticCycle_of_feasible (w:=w)
    refine ⟨hw,?_,hQ⟩
    intro i j hj
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact le_rfl
    · exact hL i j hj
  · intro hc
    obtain ⟨w,hw⟩:=F.completedRawSupport.feasible_of_noQuadraticCycle hc
    have hB : ∀ k i,(F.principalPoly k i).totalDegree≤w i := by
      intro k
      induction k with
      | zero => intro i; simpa [principalPoly,totalDegree_X] using hw.1 i
      | succ k ih =>
        intro i
        rw [principalPoly,F.principalStep_formula]
        apply max_le
        · apply Finset.sup_le
          intro j hj
          rw [degree_add_no_cancel nnrat_zero_sum_free,totalDegree_X]
          exact max_le ((ih j).trans (hw.2.1 i j (Finset.mem_insert_of_mem hj))) (hw.1 i)
        · apply Finset.sup_le
          intro p hp
          rw [degree_add_no_cancel nnrat_zero_sum_free]
          have h1:=totalDegree_mul (F.principalPoly k p.1) (X p.2 : Poly ι)
          have h2:=totalDegree_mul (X p.1 : Poly ι) (F.principalPoly k p.2)
          rw [totalDegree_X] at h1 h2
          have h3:=ih p.1
          have h4:=ih p.2
          have h5:=hw.1 p.1
          have h6:=hw.1 p.2
          have h7:=hw.2.2 i p hp
          omega
    exact ⟨Finset.univ.sup w,fun k i=>(hB k i).trans (Finset.le_sup (Finset.mem_univ i))⟩


end RawSystem
end PositiveQuadratic.ConstantsCandidate
