/- The two 3-by-2 canonical spaces are not the same left/right orbit.
   Native invariant: two rank-one maps have unequal kernels. -/
import SplitThreeIndependentCount
set_option autoImplicit false
namespace P029.ThreeTwoDisjoint
open P029.NativeCriterion P029.NativeNormalForms P029.SplitRing
open P029.MarkingOrbits P029.DependentStab P029.IndependentCount

variable {k : Type*} [Field k] {u : Nat}
def RankOne (h : Rect k u) : Prop :=
  ∃ w : W k,w≠0 ∧ (∃ x : U k u,h.mulVec x=w) ∧
    ∀ x : U k u,∃ a : k,h.mulVec x=a • w

def HasDistinctRankOneKernels (T : Submodule k (Rect k u)) : Prop :=
  ∃ h1∈T,∃ h2∈T, RankOne h1 ∧ RankOne h2 ∧
    ∃ x : U k u,h1.mulVec x=0 ∧ h2.mulVec x≠0

theorem rankOne_action (g : LR k u) (h : Rect k u) (hr : RankOne h) :
    RankOne (g • h) := by
  obtain ⟨w,hw,⟨x,hx⟩,hall⟩ := hr
  let P:=g.1⁻¹
  let Q:=g.2
  have hPs := Matrix.mulVec_surjective_iff_isUnit.mpr P.isUnit
  have hQi := Matrix.mulVec_injective_iff_isUnit.mpr Q.isUnit
  refine ⟨Q.val.mulVec w,?_,?_,?_⟩
  · intro hz
    exact hw (hQi (hz.trans (Matrix.mulVec_zero Q.val).symm))
  · obtain ⟨y,hy⟩ := hPs x
    refine ⟨y,?_⟩
    change (Q.val*h*P.val).mulVec y=Q.val.mulVec w
    rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,hy,hx]
  · intro y
    obtain ⟨a,ha⟩ := hall (P.val.mulVec y)
    refine ⟨a,?_⟩
    change (Q.val*h*P.val).mulVec y=a • Q.val.mulVec w
    rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,ha,Matrix.mulVec_smul]

theorem distinct_kernels_action (T T' : Submodule k (Rect k u)) (g : LR k u)
    (hm : ∀ h∈T,g • h∈T') (h : HasDistinctRankOneKernels T) :
    HasDistinctRankOneKernels T' := by
  obtain ⟨h1,hh1,h2,hh2,hr1,hr2,x,hx1,hx2⟩ := h
  let P := g.1⁻¹
  let Q := g.2
  obtain ⟨y,hy⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr P.isUnit x
  refine ⟨g • h1,hm h1 hh1,g • h2,hm h2 hh2,rankOne_action _ _ hr1,rankOne_action _ _ hr2,y,?_,?_⟩
  · change (Q.val*h1*P.val).mulVec y=0
    rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,hy,hx1,Matrix.mulVec_zero]
  · change (Q.val*h2*P.val).mulVec y≠0
    rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,hy]
    intro hh
    exact hx2 (Matrix.mulVec_injective_iff_isUnit.mpr Q.isUnit (hh.trans (Matrix.mulVec_zero Q.val).symm))

theorem ind_rankOne (j : Fin 3) : RankOne (basis j) := by
  refine ⟨seed j,seed_ne j,⟨Pi.single j 1,?_⟩,?_⟩
  · rw [basis_action]; simp
  · intro x
    exact ⟨x j,basis_action j x⟩

theorem ind_distinct : HasDistinctRankOneKernels indT := by
  refine ⟨basis 0,basis_mem 0,basis 1,basis_mem 1,ind_rankOne 0,ind_rankOne 1,Pi.single 1 1,?_,?_⟩
  · rw [basis_action]; simp
  · rw [basis_action]; simpa using seed_ne 1

theorem dep_rankOne_iff_kernel (h : Rect F 3) (hh:h∈depT) (hr : RankOne h)
    (x : Fin 3 → F) : h.mulVec x=0 ↔ x 0=0 := by
  obtain ⟨s,t,v,rfl⟩ := (dep_mem h).mp hh
  obtain ⟨w,hw,⟨y,hy⟩,hall⟩ := hr
  have hv : v=0 := by
    by_contra hn
    have hv1 := binary_nonzero_one v hn
    obtain ⟨a,ha⟩ := hall (Pi.single 1 1)
    obtain ⟨b,hb⟩ := hall (Pi.single 2 1)
    rw [Matrix.mulVec_single_one] at ha hb
    have ea : (Pi.single 0 1 : W F)=a • w := by
      rw [← ha]
      ext i
      fin_cases i <;> simp [dependentForm,Matrix.col,hv1]
    have eb : (Pi.single 1 1 : W F)=b • w := by
      rw [← hb]
      ext i
      fin_cases i <;> simp [dependentForm,Matrix.col,hv1]
    have an : a≠0 := by
      intro h0; rw [h0,zero_smul] at ea
      have he := congrFun ea 0
      simp at he
    have bn : b≠0 := by
      intro h0; rw [h0,zero_smul] at eb
      have he := congrFun eb 1
      simp at he
    rw [binary_nonzero_one _ an,one_smul] at ea
    rw [binary_nonzero_one _ bn,one_smul] at eb
    have he := congrFun (ea.trans eb.symm) 0
    simp at he
  have hFormula (z : U F 3) :
      (dependentForm s t v).mulVec z=z 0 • ![s,t] := by
    ext i
    fin_cases i <;> simp [Matrix.mulVec,dotProduct,Fin.sum_univ_three,dependentForm,hv,Pi.smul_apply,smul_eq_mul,mul_comm]
  have hst : (![s,t] : W F)≠0 := by
    intro hz
    rw [hFormula,hz,smul_zero] at hy
    exact hw hy.symm
  rw [hFormula]
  constructor
  · intro hz
    by_contra hn
    rw [binary_nonzero_one _ hn,one_smul] at hz
    exact hst hz
  · intro hz
    rw [hz,zero_smul]

theorem dep_not_distinct : ¬ HasDistinctRankOneKernels (depT : Submodule F (Rect F 3)) := by
  rintro ⟨h1,hh1,h2,hh2,hr1,hr2,x,hx1,hx2⟩
  have h0 := (dep_rankOne_iff_kernel h1 hh1 hr1 x).mp hx1
  exact hx2 ((dep_rankOne_iff_kernel h2 hh2 hr2 x).mpr h0)

theorem indep_dep_disjoint :
    ¬ ∃ g : LR F 3,∀ h : Rect F 3,h∈indT ↔ g • h∈depT := by
  rintro ⟨g,hg⟩
  exact dep_not_distinct (distinct_kernels_action indT depT g (fun h hh=>(hg h).mp hh) ind_distinct)

#print axioms rankOne_action
#print axioms distinct_kernels_action
#print axioms dep_rankOne_iff_kernel
#print axioms indep_dep_disjoint
end P029.ThreeTwoDisjoint
