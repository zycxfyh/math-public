/- General-rank actual quotient and scalar-endomorphism argument.
   NOT kernel checked. Reuses the qualified arbitrary-field eventual ring,
   delta/mask/tail maps, and the separate hyperplane rigidity module.
   No d^2 finite enumeration, no assumed correctness of localization. -/
import IMM28HyperplaneRigidity
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.RingTheory.Finiteness.Basic

set_option autoImplicit false
namespace IMM28.GeneralRank
noncomputable section
open scoped BigOperators
variable (k : Type) [Field k] (d : Nat)

abbrev Free := Fin d → R k

def atVec (z : Free k d) (n : Nat) : E k d := fun i=>coord k (z i) n

def tailVec (z : Free k d) : E k d := fun i=>tail k (z i)

theorem atVec_zero (n : Nat) : atVec k d 0 n=0 := by ext i; simp [atVec]

theorem atVec_add (z w : Free k d) (n : Nat) :
    atVec k d (z+w) n=atVec k d z n+atVec k d w n := by
  ext i; simp [atVec]

theorem atVec_smul (r : R k) (z : Free k d) (n : Nat) :
    atVec k d (r • z) n=coord k r n • atVec k d z n := by
  ext i; simp [atVec,Pi.smul_apply,smul_eq_mul]

theorem atVec_sub (z w : Free k d) (n : Nat) :
    atVec k d (z-w) n=atVec k d z n-atVec k d w n := by
  ext i; simp [atVec]

theorem cofinal_residue (N j : Nat) (hj:j<d+1) :
    ∃ n≥N,n%(d+1)=j := by
  refine ⟨(d+1)*N+j,?_,?_⟩
  · rw [Nat.add_mul,one_mul]; omega
  · simp [Nat.add_mod,Nat.mul_mod,Nat.mod_eq_of_lt hj]

theorem uniform_tail (z : Free k d) :
    ∃ N,∀ n≥N,atVec k d z n=tailVec k d z := by
  classical
  let cutoff : Fin d→Nat := fun i=>Classical.choose (tail_spec k (z i))
  refine ⟨∑ i : Fin d,cutoff i,?_⟩
  intro n hn
  ext i
  have hi : cutoff i≤∑ j : Fin d, cutoff j :=
    Finset.single_le_sum (fun _ _=>Nat.zero_le _) (Finset.mem_univ i)
  exact Classical.choose_spec (tail_spec k (z i)) n (le_trans hi hn)

def relations : Submodule (R k) (Free k d) where
  carrier := {z | ∀ n,periodicForm d n (atVec k d z n : E k d)=0}
  zero_mem' := by intro n; rw [atVec_zero,map_zero]
  add_mem' := by intro z w hz hw n; rw [atVec_add,map_add,hz n,hw n,add_zero]
  smul_mem' := by intro r z hz n; rw [atVec_smul,map_smul,hz n,smul_zero]

theorem relation_tail_zero (z : Free k d) (hz:z∈relations k d) :
    tailVec k d z=0 := by
  obtain ⟨N,hN⟩ := uniform_tail k d z
  ext i
  obtain ⟨n,hn,hmod⟩ := cofinal_residue d N i.val (by omega)
  have h := hz n
  rw [hN n hn] at h
  simpa [periodicForm,hmod,i.isLt,coordinate] using h

theorem relation_eventual_zero (z : Free k d) (hz:z∈relations k d) :
    ∃ N,∀ n≥N,atVec k d z n=0 := by
  obtain ⟨N,hN⟩ := uniform_tail k d z
  exact ⟨N,fun n hn=>(hN n hn).trans (relation_tail_zero k d z hz)⟩

abbrev Quot := (Free k d) ⧸ relations k d
abbrev quotientMap : Free k d →ₗ[R k] Quot k d := (relations k d).mkQ

theorem finite_quotient : Module.Finite (R k) (Quot k d) :=
  Module.Finite.of_surjective (quotientMap k d) (relations k d).mkQ_surjective

def basis (i : Fin d) : Free k d := Pi.single i 1

theorem expansion (z : Free k d) : ∑ i : Fin d,z i • basis k d i=z := by
  classical
  ext j
  simp [basis,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.single_apply,mul_ite,Finset.sum_ite_eq]

def liftColumns (X : Fin d→Free k d) : Free k d→ₗ[R k] Free k d :=
  ∑ i : Fin d,(LinearMap.proj i).smulRight (X i)

theorem lift_eval (X : Fin d→Free k d) (z : Free k d) :
    liftColumns k d X z=∑ i : Fin d,z i • X i := by
  simp [liftColumns]

theorem lift_basis (X : Fin d→Free k d) (i : Fin d) : liftColumns k d X (basis k d i)=X i := by
  classical
  rw [lift_eval]
  simp [basis,Pi.single_apply,ite_smul,Finset.sum_ite_eq']

theorem actual_end_lifts (f : Quot k d→ₗ[R k] Quot k d) :
    ∃ X : Fin d→Free k d,
      (∀ z,quotientMap k d (liftColumns k d X z)=f (quotientMap k d z)) ∧
      (∀ z∈relations k d,liftColumns k d X z∈relations k d) := by
  classical
  choose X hX using fun i : Fin d=>(relations k d).mkQ_surjective (f (quotientMap k d (basis k d i)))
  have hl : ∀ z,quotientMap k d (liftColumns k d X z)=f (quotientMap k d z) := by
    intro z
    rw [lift_eval,map_sum]
    simp only [map_smul,hX]
    calc
      ∑ i : Fin d,z i • f (quotientMap k d (basis k d i)) =
        f (∑ i : Fin d,z i • quotientMap k d (basis k d i)):=by rw [map_sum]; simp [map_smul]
      _=f (quotientMap k d (∑ i : Fin d,z i • basis k d i)):=by rw [map_sum]; simp [map_smul]
      _=_:=by rw [expansion]
  refine ⟨X,hl,?_⟩
  intro z hz
  apply (Submodule.Quotient.mk_eq_zero (relations k d)).mp
  change quotientMap k d (liftColumns k d X z)=0
  have hq:quotientMap k d z=0:=(Submodule.Quotient.mk_eq_zero (relations k d)).mpr hz
  rw [hl,hq,map_zero]

def pointLift (X : Fin d→Free k d) (n : Nat) : E k d→ₗ[k] E k d :=
  ∑ i : Fin d,(coordinate i).smulRight (atVec k d (X i) n)

def eventualLift (X : Fin d→Free k d) : E k d→ₗ[k] E k d :=
  ∑ i : Fin d,(coordinate i).smulRight (tailVec k d (X i))

theorem pointLift_eval (X : Fin d→Free k d)(n:Nat)(x:E k d) :
    pointLift k d X n x=∑ i : Fin d,x i • atVec k d (X i) n := by
  simp [pointLift,coordinate]

theorem lift_point_eq (X : Fin d→Free k d) (n : Nat) (z : Free k d) :
    atVec k d (liftColumns k d X z) n=pointLift k d X n (atVec k d z n) := by
  rw [lift_eval,pointLift_eval]
  ext j
  let ev : R k→+* k:= {
    toFun:=fun r=>coord k r n
    map_one':=rfl
    map_mul':=fun _ _=>rfl
    map_zero':=rfl
    map_add':=fun _ _=>rfl }
  change ev ((∑ i : Fin d,z i • X i) j)=_
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [map_sum]
  rfl

theorem uniform_lift_tail (X : Fin d→Free k d) :
    ∃ N,∀ n≥N,pointLift k d X n=eventualLift k d X := by
  classical
  let cutoff : Fin d→Nat := fun i=>Classical.choose (uniform_tail k d (X i))
  refine ⟨∑ i : Fin d,cutoff i,?_⟩
  intro n hn
  unfold pointLift eventualLift
  apply Finset.sum_congr rfl
  intro i _
  have hi : cutoff i≤∑ j : Fin d,cutoff j :=
    Finset.single_le_sum (fun _ _=>Nat.zero_le _) (Finset.mem_univ i)
  rw [Classical.choose_spec (uniform_tail k d (X i)) n (le_trans hi hn)]

def spike (n : Nat) (x : E k d) : Free k d :=
  fun i=>constant k (x i)*delta k n

theorem at_spike (n m : Nat) (x : E k d) :
    atVec k d (spike k d n x) m=if m=n then x else 0 := by
  by_cases h:m=n <;> ext i <;> simp [atVec,spike,h]

theorem point_preserves (X : Fin d→Free k d)
    (stable : ∀ z∈relations k d,liftColumns k d X z∈relations k d) (n : Nat) :
    Preserves (pointLift k d X n) (periodicForm d n) := by
  intro x hx
  have hz : spike k d n x∈relations k d := by
    intro m
    rw [at_spike]
    by_cases h:m=n
    · subst m; simpa using hx
    · simp [h]
  have h := stable _ hz n
  rw [lift_point_eq,at_spike,if_pos rfl] at h
  exact h

theorem eventual_rigid (hd:0<d) (X : Fin d→Free k d)
    (stable : ∀ z∈relations k d,liftColumns k d X z∈relations k d) :
    IsScalar (eventualLift k d X) := by
  obtain ⟨N,hN⟩ := uniform_lift_tail k d X
  apply canonical_rigidity hd
  · intro i
    obtain ⟨n,hn,he⟩ := cofinal_residue d N i.val (by omega)
    have h := point_preserves k d X stable n
    rw [hN n hn] at h
    simpa [periodicForm,he,i.isLt] using h
  · obtain ⟨n,hn,he⟩ := cofinal_residue d N d (by omega)
    have h := point_preserves k d X stable n
    rw [hN n hn] at h
    simpa [periodicForm,he] using h

def scalarAt (hd:0<d) (X : Fin d→Free k d) (n : Nat) : k :=
  periodicForm d n (pointLift k d X n (periodicSection d hd n))

theorem scalarAt_eventual (hd:0<d) (X : Fin d→Free k d)
    (stable : ∀ z∈relations k d,liftColumns k d X z∈relations k d) :
    EventuallyConstant k (scalarAt k d hd X) := by
  obtain ⟨N,hN⟩ := uniform_lift_tail k d X
  obtain ⟨c,hc⟩ := eventual_rigid k d hd X stable
  refine ⟨c,N,?_⟩
  intro n hn
  rw [scalarAt,hN n hn,hc,map_smul,periodicSection_unit,smul_eq_mul,mul_one]

def scalarR (hd:0<d) (X : Fin d→Free k d)
    (stable : ∀ z∈relations k d,liftColumns k d X z∈relations k d) : R k :=
  ⟨scalarAt k d hd X,scalarAt_eventual k d hd X stable⟩

/-- All quotient endmaps are scalar. Rather than proving column equalities
    one by one, show the entire ambient linear difference lies in K. -/
theorem all_endomorphisms_scalar_general (hd:0<d)
    (f : Quot k d→ₗ[R k] Quot k d) :
    ∃ r : R k,∀ m,f m=r • m := by
  obtain ⟨X,hLift,hStable⟩ := actual_end_lifts k d f
  let r := scalarR k d hd X hStable
  have hdiff (z : Free k d) : liftColumns k d X z-r • z∈relations k d := by
    intro n
    rw [atVec_sub,atVec_smul,lift_point_eq,map_sub,map_smul]
    have hf := functional_factor (pointLift k d X n) (periodicForm d n)
      (periodicSection d hd n) (periodicSection_unit d hd n)
      (point_preserves k d X hStable n) (atVec k d z n)
    change periodicForm d n (pointLift k d X n (atVec k d z n))-
      scalarAt k d hd X n * periodicForm d n (atVec k d z n)=0
    rw [hf,scalarAt,mul_comm (periodicForm d n (atVec k d z n)),sub_self]
  refine ⟨r,?_⟩
  intro m
  obtain ⟨z,rfl⟩ := (relations k d).mkQ_surjective m
  have h := (Submodule.Quotient.mk_eq_zero (relations k d)).mpr (hdiff z)
  change quotientMap k d (liftColumns k d X z-r • z)=0 at h
  rw [map_sub,map_smul,hLift,sub_eq_zero] at h
  exact h

#print axioms relation_tail_zero
#print axioms finite_quotient
#print axioms actual_end_lifts
#print axioms eventual_rigid
#print axioms all_endomorphisms_scalar_general
end
end IMM28.GeneralRank
