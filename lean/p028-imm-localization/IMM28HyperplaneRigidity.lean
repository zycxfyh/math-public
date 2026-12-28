/- General-rank strengthening of the P028 counterexample.
   Source candidate, NOT kernel checked. Native vector spaces and linear maps.
   Any d+1 canonical hyperplanes force scalar; d or fewer arbitrary
   hyperplanes do not, in every field, including characteristic two. -/
import IMM28Ring
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Pi
set_option autoImplicit false
namespace IMM28.GeneralRank
noncomputable section
open scoped BigOperators
variable {k : Type} [Field k]

abbrev E (k : Type) (d : Nat) := Fin d → k

def axis {d : Nat} (i : Fin d) : E k d := Pi.single i 1

def coordinate {d : Nat} (i : Fin d) : E k d →ₗ[k] k :=
  LinearMap.proj i

def sumForm (d : Nat) : E k d →ₗ[k] k :=
  ∑ i : Fin d, coordinate i

theorem axis_apply {d : Nat} (i j : Fin d) :
    (axis (k:=k) i) j = if j=i then 1 else 0 := by
  by_cases h:j=i <;> simp [axis,h]

theorem axis_sum {d : Nat} (i : Fin d) : sumForm d (axis (k:=k) i)=1 := by
  simp [sumForm, coordinate, axis_apply, Finset.sum_ite_eq']

theorem axis_expansion {d : Nat} (x : E k d) :
    ∑ i : Fin d,x i • axis i = x := by
  classical
  ext j
  simp [axis_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]

def Preserves {d : Nat} (A : E k d →ₗ[k] E k d)
    (ell : E k d →ₗ[k] k) : Prop :=
  ∀ x,ell x=0 → ell (A x)=0

def IsScalar {d : Nat} (A : E k d →ₗ[k] E k d) : Prop :=
  ∃ c : k,∀ x,A x=c • x

/-- A preserved coordinate kernel implies its diagonal coefficient gives
    all output coordinates. No rank or diagonal hypothesis is assumed. -/
theorem coord_factor {d : Nat} (A : E k d →ₗ[k] E k d)
    (i : Fin d) (hp : Preserves A (coordinate i)) (x : E k d) :
    A x i=x i * A (axis i) i := by
  let y := x-x i • axis i
  have hy : coordinate i y=0 := by simp [y,coordinate,axis_apply]
  have h := hp y hy
  change A y i=0 at h
  simp only [y,map_sub,map_smul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at h
  exact sub_eq_zero.mp h

theorem canonical_rigidity {d : Nat} (hd : 0<d)
    (A : E k d →ₗ[k] E k d)
    (hc : ∀ i : Fin d,Preserves A (coordinate i))
    (hs : Preserves A (sumForm d)) : IsScalar A := by
  let o : Fin d := ⟨0,hd⟩
  let c : k := A (axis o) o
  have diagonal (i j : Fin d) : A (axis i) j =
      (if j=i then A (axis i) i else 0) := by
    rw [coord_factor A j (hc j),axis_apply]
    by_cases h:j=i
    · subst j; simp
    · simp [h]
  have sumDiagonal (i : Fin d) : sumForm d (A (axis i))=A (axis i) i := by
    simp only [sumForm,LinearMap.sum_apply,coordinate,LinearMap.proj_apply]
    calc
      ∑ j : Fin d,A (axis i) j = ∑ j : Fin d,if j=i then A (axis i) i else 0 := Finset.sum_congr rfl (fun j _=>diagonal i j)
      _ = _ := by simp
  have all_eq (i : Fin d) : A (axis i) i=c := by
    have h0 : sumForm (k:=k) d (axis i-axis o)=0 := by rw [map_sub,axis_sum,axis_sum,sub_self]
    have h := hs (axis i-axis o) h0
    rw [map_sub,map_sub,sumDiagonal,sumDiagonal,sub_eq_zero] at h
    exact h
  refine ⟨c,?_⟩
  intro x
  ext i
  rw [coord_factor A i (hc i),all_eq]
  exact mul_comm _ _

/-- General preserved-kernel factorization through a nonzero covector,
    with the actual chosen unit section. -/
theorem functional_factor {d : Nat} (A : E k d →ₗ[k] E k d)
    (ell : E k d →ₗ[k] k) (u : E k d) (hu : ell u=1)
    (hp : Preserves A ell) (x : E k d) :
    ell (A x)=ell x * ell (A u) := by
  have hy : ell (x-ell x • u)=0 := by
    rw [map_sub,map_smul,smul_eq_mul,hu,mul_one,sub_self]
  have h := hp _ hy
  simpa only [map_sub,map_smul,smul_eq_mul,sub_eq_zero] using h

def rankOne {d : Nat} (i : Fin d) (u : E k d) : E k d →ₗ[k] E k d where
  toFun x := x i • u
  map_add' x y := by rw [Pi.add_apply,add_smul]
  map_smul' r x := by simp [Pi.smul_apply,smul_eq_mul,smul_smul]

theorem rankOne_not_scalar {d : Nat} (hd : 2≤d) (i : Fin d) (u : E k d)
    (hu:u≠0) : ¬ IsScalar (rankOne i u) := by
  rintro ⟨c,hc⟩
  have hex : ∃ j : Fin d,j≠i := by
    by_cases h:i.val=0
    · exact ⟨⟨1,by omega⟩,fun he=>by have hh:=congrArg Fin.val he; simp [h] at hh⟩
    · exact ⟨⟨0,by omega⟩,fun he=>h ((congrArg Fin.val he).symm)⟩
  obtain ⟨j,hj⟩ := hex
  have hzero := hc (axis j)
  change (axis (k:=k) j i) • u=c • axis j at hzero
  rw [axis_apply,if_neg (Ne.symm hj),zero_smul] at hzero
  have hc0 : c=0 := by simpa [axis_apply] using (congrFun hzero j).symm
  have hbad := hc (axis i)
  change (axis (k:=k) i i) • u=c • axis i at hbad
  simp [axis_apply,hc0] at hbad
  exact hu hbad

def joint {d m : Nat} (ell : Fin m → E k d →ₗ[k] k) : E k d →ₗ[k] E k m :=
  LinearMap.pi ell

/-- Sharp lower bound: any indexed family of at most d linear hyperplanes
    admits a non-scalar preserving map. Covectors may even be zero/repeated.
    Proof is constructive in the common-kernel vs full-rank dichotomy. -/
theorem at_most_d_not_rigid {d m : Nat} (hd:2≤d) (hm:m≤d)
    (ell : Fin m → E k d →ₗ[k] k) :
    ∃ A : E k d →ₗ[k] E k d,(∀ j,Preserves A (ell j)) ∧ ¬ IsScalar A := by
  classical
  let L:=joint ell
  by_cases hi:Function.Injective L
  · have hdim : d≤m := by
      have h := LinearMap.finrank_le_finrank_of_injective hi
      simpa [E] using h
    have heq : m=d := le_antisymm hm hdim
    have hs : Function.Surjective L :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [E,heq])).mp hi
    let f : E k d ≃ₗ[k] E k m := LinearEquiv.ofBijective L ⟨hi,hs⟩
    let j:Fin m := ⟨0,by omega⟩
    let B : E k m →ₗ[k] E k m := rankOne j (axis j)
    let A := f.symm.toLinearMap.comp (B.comp f.toLinearMap)
    have action (x : E k d) : f (A x)=B (f x) := by simp [A]
    have eval (x : E k d) (i : Fin m) : f x i=ell i x := rfl
    refine ⟨A,?_,?_⟩
    · intro i x hx
      rw [← eval,action]
      change (f x j • axis j : E k m) i=0
      by_cases h:i=j
      · subst i; simp [eval,hx]
      · simp [axis_apply,h]
    · rintro ⟨c,hc⟩
      apply rankOne_not_scalar (k:=k) (show 2≤m by omega) j (axis j)
      · intro h0
        simpa [axis_apply] using congrFun h0 j
      · refine ⟨c,?_⟩
        intro y
        obtain ⟨x,rfl⟩ := f.surjective y
        rw [← action,hc,map_smul]
  · have hker : ∃ u:E k d,u≠0 ∧ L u=0 := by
      by_contra h
      apply hi
      intro x y he
      apply sub_eq_zero.mp
      by_contra hxy
      exact h ⟨x-y,hxy,by rw [map_sub,he,sub_self]⟩
    obtain ⟨u,hu,hLu⟩:=hker
    let i:Fin d := ⟨0,by omega⟩
    refine ⟨rankOne i u,?_,rankOne_not_scalar hd i u hu⟩
    intro j x _
    have hj : ell j u=0 := congrFun hLu j
    change ell j (x i • u)=0
    rw [map_smul,hj,smul_zero]

/-- The d+1 nonzero covectors in the actual periodic construction. -/
def periodicForm (d : Nat) (n : Nat) : E k d →ₗ[k] k :=
  if h:n%(d+1)<d then coordinate ⟨n%(d+1),h⟩ else sumForm d

def periodicSection (d : Nat) (hd:0<d) (n : Nat) : E k d :=
  if h:n%(d+1)<d then axis ⟨n%(d+1),h⟩ else axis ⟨0,hd⟩

theorem periodicSection_unit (d : Nat) (hd:0<d) (n : Nat) :
    periodicForm d n (periodicSection d hd n : E k d)=1 := by
  unfold periodicForm periodicSection
  split <;> simp_all [coordinate,axis_apply,axis_sum]

#print axioms canonical_rigidity
#print axioms functional_factor
#print axioms at_most_d_not_rigid
#print axioms periodicSection_unit
end
end IMM28.GeneralRank
