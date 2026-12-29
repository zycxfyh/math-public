import ConstantsPlenaryMonic
import IndependentBooleanAudit
import IndependentPrincipalRankAudit

namespace PositiveQuadratic.ConstantsCandidate
open MvPolynomial Relation
universe u
variable {ι : Type u} [Fintype ι] [DecidableEq ι]

namespace RawSystem
variable (F : RawSystem (ι := ι))

theorem original_plenary_dimension_bound
    (h:∃m:ℕ,0<m ∧ ∃c:ℕ→ℚ,F.PlenaryMonic m c) :
    ∀k i,(F.plenaryRational k i).totalDegree≤2^(Fintype.card ι-1) := by
  have hB := F.plenary_monic_iff_bounded.mp h
  simp only [F.plenaryRational_degree] at hB ⊢
  exact F.bounded_dimension_upper hB

theorem homogeneous_principal_implies_plenary
    (h:∃m:ℕ,0<m ∧ ∃c:ℕ→ℚ,F.PrincipalHomogeneous m c) :
    ∃m:ℕ,0<m ∧ ∃c:ℕ→ℚ,F.PlenaryMonic m c := by
  obtain ⟨m,hm,c,h⟩:=h
  exact F.plenary_monic_iff_bounded.mpr
    ⟨2^(min (Fintype.card ι-1) (m-1)),F.original_rank_degree_bound m hm c h⟩

/-- The original fixed nonnegative class is literally a special raw system. -/
def ofSystem (G : System (ι:=ι) ℚ≥0) : RawSystem (ι:=ι) where
  S := ⟨∅,G.S.L,G.S.Q⟩
  c := fun _=>0
  l := G.l
  q := G.q
  cne := by simp
  lne := G.lne
  qne := G.qne

theorem ofSystem_coordinates (G:System (ι:=ι) ℚ≥0) (k:ℕ) :
    (ofSystem G).coordinates k=G.coordinates k := by
  induction k with
  | zero=>rfl
  | succ k ih=>
    funext i
    rw [coordinates,ih]
    simp [step,constant,ofSystem,System.coordinates,System.polyStep]

theorem ofSystem_product (G:System (ι:=ι) ℚ≥0) (x y:BaricSpace ι) :
    (ofSystem G).baricMul x y=G.baricMul x y := by
  apply Prod.ext
  · rfl
  · funext i
    simp [baricMul,rationalConstant,ofSystem,System.baricMul,System.rational,System.mapSystem,NNRat.coeHom]

theorem ofSystem_principalAt (G:System (ι:=ι) ℚ≥0) (x:BaricSpace ι) (k:ℕ) :
    (ofSystem G).principalAt x k=G.principalAt x k := by
  induction k with
  | zero=>rfl
  | succ k ih=>rw [principalAt,ih,ofSystem_product,System.principalAt]

theorem ofSystem_homogeneous (G:System (ι:=ι) ℚ≥0) (m:ℕ) (c:ℕ→ℚ) :
    (ofSystem G).PrincipalHomogeneous m c ↔ G.PrincipalHomogeneous m c := by
  simp only [PrincipalHomogeneous,System.PrincipalHomogeneous,ofSystem_principalAt]

end RawSystem

/-- F(x,y)=(xy,1), a genuine nonnegative constant-coordinate
counterexample to the earlier equivalence of principal and plenary identities. -/
def constantExample : RawSystem (ι:=Fin 2) where
  S := ⟨{1},fun _=>∅,fun i=>if i=0 then {(0,1)} else ∅⟩
  c := fun _=>1
  l := fun _ _=>1
  q := fun _ _=>1
  cne := by intros;simp
  lne := by intros;simp
  qne := by intros;simp

theorem example_plenary_monic :
    ∃ m:ℕ,0<m ∧ ∃c:ℕ→ℚ,constantExample.PlenaryMonic m c := by
  refine ⟨2,by decide,fun k=>if k=1 then -1 else 0,?_⟩
  intro u
  apply Prod.ext
  · simp [RawSystem.plenary,RawSystem.baricMul,Finset.sum_range_succ]
  · funext i
    fin_cases i <;>
      simp [RawSystem.plenary,RawSystem.baricMul,RawSystem.rationalConstant,
        constantExample,Finset.sum_range_succ] <;> ring

theorem example_no_principal :
    ¬∃m:ℕ,0<m ∧ ∃c:ℕ→ℚ,constantExample.PrincipalHomogeneous m c := by
  intro h
  have hn := constantExample.homogeneous_principal_iff_raw_noQuadraticCycle.mp h
  have hq : (0,1)∈constantExample.completedRawSupport.Q 0 := by
    simp [constantExample,RawSystem.completedRawSupport]
  exact (hn 0 (0,1) hq).1 ReflTransGen.refl

def zeroExample : RawSystem (ι:=Fin 3) where
  S:=supportControl
  c:=fun _=>1
  l:=fun _ _=>1
  q:=fun _ _=>1
  cne:=by intros;simp
  lne:=by intros;simp
  qne:=by intros;simp

theorem actual_zero_control :
    zeroExample.coordinates 2 0=0 ∧ zeroExample.coordinates 2 1=0 ∧
      zeroExample.coordinates 2 2=C 1 := by
  simp [RawSystem.coordinates,RawSystem.step,RawSystem.constant,zeroExample,supportControl]

theorem original_sharp_chain (n:ℕ) (hn:0<n) :
    let F:=RawSystem.ofSystem (chainSystem n)
    (∃ c,F.PrincipalHomogeneous n c) ∧
    (∀ m c,F.PrincipalHomogeneous m c→n+1≤m+1) ∧
    (∀ k i,(F.plenaryRational k i).totalDegree≤2^(n-1)) ∧
    (∃ k i,(F.plenaryRational k i).totalDegree=2^(n-1)) := by
  let F:=RawSystem.ofSystem (chainSystem n)
  obtain ⟨hc,hmin,hb,hs⟩:=chain_homogeneous_sharp n hn
  change (∃ c,F.PrincipalHomogeneous n c) ∧
    (∀ m c,F.PrincipalHomogeneous m c→n+1≤m+1) ∧
    (∀ k i,(F.plenaryRational k i).totalDegree≤2^(n-1)) ∧
    (∃ k i,(F.plenaryRational k i).totalDegree=2^(n-1))
  obtain ⟨c,hc⟩:=hc
  have hF:F.PrincipalHomogeneous n c:=(RawSystem.ofSystem_homogeneous _ _ _).mpr hc
  refine ⟨⟨c,hF⟩,fun m c h=>hmin m c ((RawSystem.ofSystem_homogeneous _ _ _).mp h),?_,?_⟩
  · intro k i
    simpa using F.original_rank_degree_bound n hn c hF k i
  · obtain ⟨k,i,hi⟩:=hs
    refine ⟨k,i,?_⟩
    have hcoord : F.plenaryRational k i=(chainSystem n).rational.coordinates k i := by
      rw [RawSystem.plenaryRational,show F.coordinates k=(chainSystem n).coordinates k from RawSystem.ofSystem_coordinates _ _,
        System.rational,System.coordinates_map]
    rw [hcoord]
    simpa using hi

#check RawSystem.polynomial_support_stabilization
#check RawSystem.stable_bounded_iff
#check RawSystem.original_plenary_dimension_bound
#check RawSystem.homogeneous_principal_iff_raw_noQuadraticCycle
#check RawSystem.plenary_monic_iff_live_noQuadraticCycle
#check RawSystem.original_rank_degree_bound
#check example_plenary_monic
#check example_no_principal
#check actual_zero_control

#print axioms RawSystem.polynomial_support_stabilization
#print axioms RawSystem.stable_bounded_iff
#print axioms RawSystem.bounded_dimension_upper
#print axioms RawSystem.original_plenary_dimension_bound
#print axioms RawSystem.principal_bounded_iff_raw_noQuadraticCycle
#print axioms RawSystem.principal_monic_iff_raw_noQuadraticCycle
#print axioms RawSystem.normalized_implies_homogeneous
#print axioms RawSystem.homogeneous_principal_iff_raw_noQuadraticCycle
#print axioms RawSystem.plenary_monic_iff_live_noQuadraticCycle
#print axioms RawSystem.principal_eq_rational
#print axioms RawSystem.plenary_eq_rational
#print axioms RawSystem.original_rank_degree_bound
#print axioms RawSystem.homogeneous_principal_implies_plenary
#print axioms example_plenary_monic
#print axioms example_no_principal
#print axioms actual_zero_control
#print axioms original_sharp_chain
end PositiveQuadratic.ConstantsCandidate
