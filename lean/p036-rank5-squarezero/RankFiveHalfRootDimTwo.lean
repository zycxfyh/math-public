import RankFiveHalfRootRZero
import Mathlib.LinearAlgebra.Isomorphisms

/-! UNCOMPILED. The two-dimensional matrix argument inside the R²=0,
rank R=2 branch, expressed without an assumed block matrix basis. -/
namespace RankFiveHalfRoot
open LinearMap Submodule
variable {K W : Type*} [Field K] [CharZero K]
  [AddCommGroup W] [Module K W] [FiniteDimensional K W]

theorem dim_two_nilpotent_rank_le_one (A : Module.End K W)
    (hd : Module.finrank K W≤2) (hA : A^4=0) :
    imageRank A≤1 := by
  have hdim := A.finrank_range_add_finrank_ker
  change imageRank A+Module.finrank K (LinearMap.ker A)=Module.finrank K W at hdim
  have h₂ := rank_mul_lower A A
  have h₃ := rank_mul_lower A (A*A)
  have h₄ := rank_mul_lower A (A*(A*A))
  have h4' : A*(A*(A*A))=0 := by simpa [pow_succ,mul_assoc] using hA
  rw [h4'] at h₄
  have hzero : imageRank (0 : Module.End K W)=0 := by simp [imageRank]
  rw [hzero] at h₄
  omega

theorem dim_two_nilpotent_square_zero (A : Module.End K W)
    (hd : Module.finrank K W≤2) (hA : A^4=0) :
    A*A=0 := by
  by_cases ha : A=0
  · simp [ha]
  have hpos := rank_pos_of_ne_zero A ha
  have hle := dim_two_nilpotent_rank_le_one A hd hA
  have hone : Module.finrank K (LinearMap.range A)=1 := by
    change imageRank A=1
    omega
  have hstable : ∀x∈LinearMap.range A,A x∈LinearMap.range A :=
    fun x _=>⟨x,rfl⟩
  have hkill := kills_on_line A hA (LinearMap.range A) hone hstable
  ext x
  exact hkill (A x) ⟨x,rfl⟩

theorem dim_two_range_eq_ker (A : Module.End K W)
    (hd : Module.finrank K W≤2) (hA : A^4=0) (hne : A≠0) :
    LinearMap.range A=LinearMap.ker A := by
  have hpos := rank_pos_of_ne_zero A hne
  have hsq := dim_two_nilpotent_square_zero A hd hA
  have hle : LinearMap.range A≤LinearMap.ker A := by
    rintro x ⟨v,rfl⟩
    have h := congrArg (fun f : Module.End K W=>f v) hsq
    exact h
  have hdim := A.finrank_range_add_finrank_ker
  change imageRank A+Module.finrank K (LinearMap.ker A)=Module.finrank K W at hdim
  apply Submodule.eq_of_le_of_finrank_le hle
  change Module.finrank K (LinearMap.ker A) ≤ imageRank A
  omega

/-- Exact ADA=0 argument, with A,D nilpotent on a space of dimension ≤2. -/
theorem dim_two_ada_zero (A D : Module.End K W)
    (hd : Module.finrank K W≤2) (hA : A^4=0) (hD : D^4=0)
    (hADA : A*D*A=0) : A*D=0 := by
  by_cases ha : A=0
  · simp [ha]
  by_cases hd0 : D=0
  · simp [hd0]
  have hreA := dim_two_range_eq_ker A hd hA ha
  have hreD := dim_two_range_eq_ker D hd hD hd0
  have hAr := rank_pos_of_ne_zero A ha
  have hAl := dim_two_nilpotent_rank_le_one A hd hA
  have hDr := rank_pos_of_ne_zero D hd0
  have hDl := dim_two_nilpotent_rank_le_one D hd hD
  have hA1 : Module.finrank K (LinearMap.range A)=1 := by change imageRank A=1; omega
  have hD1 : Module.finrank K (LinearMap.range D)=1 := by change imageRank D=1; omega
  have hstable : ∀x∈LinearMap.range A,D x∈LinearMap.range A := by
    rintro x ⟨v,rfl⟩
    rw [hreA]
    have h := congrArg (fun f : Module.End K W=>f v) hADA
    exact h
  have hkill := kills_on_line D hD (LinearMap.range A) hA1 hstable
  have hle : LinearMap.range A≤LinearMap.range D := by
    rw [hreD]
    exact fun x hx=>hkill x hx
  have heq := Submodule.eq_of_le_of_finrank_le hle (by omega)
  ext x
  change A (D x)=0
  have hx : D x∈LinearMap.range A := by rw [heq]; exact ⟨x,rfl⟩
  rwa [hreA] at hx

theorem dim_two_common_kernel (A B : Module.End K W)
    (hd0 : 0<Module.finrank K W) (hd : Module.finrank K W≤2)
    (hA : A^4=0) (hB : B^4=0) (hAB : (A+B)^4=0) :
    ∃ x : W,x≠0 ∧ A x=0 ∧ B x=0 := by
  by_cases ha : A=0
  · obtain ⟨x,_,hx,hbx⟩ := invariant_nilpotent_kernel B hB ⊤
      (by simpa using hd0) (fun _ _=>Submodule.mem_top)
    exact ⟨x,hx,by simp [ha],hbx⟩
  have ha2 := dim_two_nilpotent_square_zero A hd hA
  have hb2 := dim_two_nilpotent_square_zero B hd hB
  have hab2 := dim_two_nilpotent_square_zero (A+B) hd hAB
  have hanti : A*B+B*A=0 := by
    rw [add_mul,mul_add,mul_add,ha2,hb2,zero_add,add_zero] at hab2
    exact hab2
  have hr := dim_two_range_eq_ker A hd hA ha
  have hstable : ∀x∈LinearMap.range A,B x∈LinearMap.range A := by
    rintro x ⟨v,rfl⟩
    rw [hr]
    change A (B (A v))=0
    have h := congrArg (fun f : Module.End K W=>f (A v)) hanti
    have hzero := congrArg (fun f : Module.End K W=>f v) ha2
    simpa [mul_apply_eq_comp,show A (A v)=0 from hzero] using h
  obtain ⟨x,hx,hne,hbx⟩ := invariant_nilpotent_kernel B hB (LinearMap.range A)
    (rank_pos_of_ne_zero A ha) hstable
  rw [hr] at hx
  exact ⟨x,hne,hx,hbx⟩

-- #print axioms dim_two_nilpotent_square_zero
-- #print axioms dim_two_ada_zero
-- #print axioms dim_two_common_kernel
end RankFiveHalfRoot
