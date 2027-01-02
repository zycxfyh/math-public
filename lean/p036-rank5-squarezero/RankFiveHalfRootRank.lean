import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

/-! UNCOMPILED P036. Rank arithmetic and the non-squarezero R branch of the
    half-root cubic kernel proof. No fixed-matrix enumeration. -/
namespace RankFiveHalfRoot
open LinearMap Submodule
variable {K W : Type*} [Field K] [CharZero K]
  [AddCommGroup W] [Module K W] [FiniteDimensional K W]

abbrev End := Module.End K W

noncomputable def imageRank (A : Module.End K W) : ℕ := Module.finrank K (LinearMap.range A)

def onRange (A B : Module.End K W) :
    LinearMap.range B →ₗ[K] W := A.comp (LinearMap.range B).subtype

theorem range_onRange (A B : Module.End K W) :
    LinearMap.range (onRange A B) = LinearMap.range (A * B) := by
  ext y
  constructor
  · rintro ⟨x,rfl⟩
    obtain ⟨v,hv⟩ := x.property
    exact ⟨v,by change A (B v) = A x.val; rw [hv]⟩
  · rintro ⟨x,rfl⟩
    exact ⟨⟨B x,⟨x,rfl⟩⟩,rfl⟩

def kerOnRangeEquiv (A B : Module.End K W) :
    LinearMap.ker (onRange A B) ≃ₗ[K]
      (LinearMap.range B ⊓ LinearMap.ker A : Submodule K W) where
  toFun x := ⟨x.val.val, x.val.property, x.property⟩
  invFun x := ⟨⟨x.val,x.property.1⟩,x.property.2⟩
  left_inv x := by rfl
  right_inv x := by rfl
  map_add' x y := by rfl
  map_smul' c x := by rfl

theorem rank_mul_add_inf (A B : Module.End K W) :
    imageRank (A*B) +
      Module.finrank K (LinearMap.range B ⊓ LinearMap.ker A : Submodule K W)
      = imageRank B := by
  have h := (onRange A B).finrank_range_add_finrank_ker
  rw [range_onRange, (kerOnRangeEquiv A B).finrank_eq] at h
  exact h

theorem rank_mul_lower (A B : Module.End K W) :
    imageRank B ≤ imageRank (A*B) + Module.finrank K (LinearMap.ker A) := by
  have h := rank_mul_add_inf A B
  have hs := Submodule.finrank_mono
    (inf_le_right : LinearMap.range B ⊓ LinearMap.ker A ≤ LinearMap.ker A)
  omega

theorem rank_pos_of_ne_zero (A : Module.End K W) (h : A ≠ 0) :
    0 < imageRank A := by
  by_contra hn
  have hz : imageRank A=0 := by omega
  have hr : LinearMap.range A=⊥ := Submodule.finrank_eq_zero.mp hz
  apply h
  ext x
  have hx : A x ∈ LinearMap.range A := ⟨x,rfl⟩
  rw [hr] at hx
  simpa using hx

theorem rank_le_two_cube_zero (A : Module.End K W)
    (hd : Module.finrank K W≤4) (h3 : A^3=0) :
    imageRank A≤2 := by
  have h₁ := A.finrank_range_add_finrank_ker
  change imageRank A + Module.finrank K (LinearMap.ker A) = Module.finrank K W at h₁
  have h₂ := rank_mul_lower A A
  have h₃ := rank_mul_lower A (A*A)
  have hz : A*(A*A)=0 := by simpa [pow_succ, mul_assoc] using h3
  rw [hz] at h₃
  have hzero : imageRank (0 : Module.End K W)=0 := by simp [imageRank]
  rw [hzero] at h₃
  omega

theorem square_range_le_inf (A : Module.End K W) (h3 : A^3=0) :
    LinearMap.range (A*A) ≤ LinearMap.range A ⊓ LinearMap.ker A := by
  rintro y ⟨x,rfl⟩
  refine ⟨⟨A x,rfl⟩,?_⟩
  change A (A (A x))=0
  have h := congrArg (fun f : Module.End K W => f x) h3
  simpa [pow_succ, Module.End.mul_apply] using h

theorem square_range_line (A : Module.End K W)
    (hd : Module.finrank K W≤4) (h3 : A^3=0) (h2 : A*A≠0) :
    Module.finrank K (LinearMap.range (A*A))=1 ∧
      LinearMap.range (A*A)=LinearMap.range A ⊓ LinearMap.ker A := by
  have hx := rank_pos_of_ne_zero (A*A) h2
  have hy := rank_le_two_cube_zero A hd h3
  have hz := rank_mul_add_inf A A
  have hm := Submodule.finrank_mono (square_range_le_inf A h3)
  change imageRank (A*A) ≤
    Module.finrank K (LinearMap.range A ⊓ LinearMap.ker A : Submodule K W) at hm
  have hr : imageRank (A*A)=1 := by omega
  have hi : Module.finrank K
      (LinearMap.range A ⊓ LinearMap.ker A : Submodule K W)=1 := by omega
  refine ⟨hr,Submodule.eq_of_le_of_finrank_le (square_range_le_inf A h3) ?_⟩
  change Module.finrank K (LinearMap.range A ⊓ LinearMap.ker A : Submodule K W) ≤ imageRank (A*A)
  omega

/-- A nilpotent map sends any vector on an invariant line to zero. -/
theorem kills_of_smul (A : Module.End K W) (h4 : A^4=0)
    {w : W} (hw : w≠0) {c : K} (he : A w = c • w) : A w=0 := by
  have h := congrArg (fun f : Module.End K W => f w) h4
  have h' : A (A (A (A w)))=0 := by
    simpa [pow_succ,Module.End.mul_apply] using h
  have h'' : c • (c • (c • (c • w)))=0 := by
    calc
      _ = A (A (A (A w))) := by simp only [he,map_smul]
      _ = 0 := h'
  have hc : c=0 := by
    by_contra hne
    exact hw ((smul_eq_zero.mp ((smul_eq_zero.mp ((smul_eq_zero.mp
      ((smul_eq_zero.mp h'').resolve_left hne)).resolve_left hne)).resolve_left hne)).resolve_left hne)
  simp [he,hc]

theorem kills_on_line (A : Module.End K W) (h4 : A^4=0)
    (L : Submodule K W) (hd : Module.finrank K L=1)
    (hstable : ∀ x∈L, A x∈L) : ∀ x∈L, A x=0 := by
  intro x hx
  by_cases hzero : x=0
  · simp [hzero]
  have hl := eq_span_singleton_of_mem_of_finrank_eq_one hd hx hzero
  have hmem := hstable x hx
  rw [hl] at hmem
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hmem
  exact kills_of_smul A h4 hzero hc.symm

/-- Exact R² ≠ 0 case of the direct common annihilator proof.
        Only identities extracted from the train polynomial are used. -/
theorem common_kernel_R_square_ne_zero (Z P R : Module.End K W)
    (hd : Module.finrank K W≤4) (hZ : Z^4=0) (hP : P^4=0)
    (hR : R^3=0) (hR2 : R*R≠0)
    (h₁ : P*(R*R)+R*P*R=0)
    (h₂ : P*P*R=0) (h₃ : R*R*P=0)
    (h₄ : (P*R+R*P)*P+(2:K) • ((Z*R+R*Z)*R)=0) :
    ∃ w : W, w≠0 ∧ Z w=0 ∧ P w=0 ∧ R w=0 := by
  let L := LinearMap.range (R*R)
  obtain ⟨hLd,hLe⟩ := square_range_line R hd hR hR2
  change Module.finrank K L=1 at hLd
  change L=LinearMap.range R ⊓ LinearMap.ker R at hLe
  have hr (v : W) : R (R (R v))=0 := by
    have h := congrArg (fun f : Module.End K W => f v) hR
    simpa [pow_succ,Module.End.mul_apply] using h
  have hpr (v : W) : P (R (R v)) + R (P (R v))=0 := by
    have h := congrArg (fun f : Module.End K W => f v) h₁
    simpa [Module.End.mul_apply] using h
  have hpStable : ∀ x∈L, P x∈L := by
    rintro x ⟨v,rfl⟩
    change P (R (R v)) ∈ L
    rw [hLe]
    refine ⟨?_,?_⟩
    · refine ⟨-P (R v),?_⟩
      rw [map_neg]
      have hh := hpr v
      calc
        - R (P (R v)) = P (R (R v)) + R (P (R v)) - R (P (R v)) := by rw [hh]; simp
        _ = P (R (R v)) := by abel
    · change R (P (R (R v)))=0
      simpa [hr v] using hpr (R v)
  have hpKill := kills_on_line P hP L hLd hpStable
  have hpRR (v : W) : P (R (R v))=0 :=
    hpKill _ ⟨v,rfl⟩
  have hrPR (v : W) : R (P (R v))=0 := by simpa [hpRR v] using hpr v
  have hppR (v : W) : P (P (R v))=0 := by
    have h := congrArg (fun f : Module.End K W => f v) h₂
    simpa [Module.End.mul_apply] using h
  have hrrP (v : W) : R (R (P v))=0 := by
    have h := congrArg (fun f : Module.End K W => f v) h₃
    simpa [Module.End.mul_apply] using h
  have hprP (v : W) : P (R (P v))=0 := by
    apply hpKill
    rw [hLe]
    exact ⟨⟨P v,rfl⟩,hrrP v⟩
  have hab (v : W) :
      P (R (P v)) + R (P (P v)) +
        (2:K) • (Z (R (R v))+R (Z (R v)))=0 := by
    have h := congrArg (fun f : Module.End K W => f v) h₄
    simpa [Module.End.mul_apply] using h
  have hrzRR (v : W) : R (Z (R (R v)))=0 := by
    have h := hab (R v)
    simp only [hrPR,hppR,hr,map_zero,zero_add,add_zero] at h
    exact (smul_eq_zero.mp h).resolve_left (by norm_num)
  have hzStable : ∀ x∈L, Z x∈L := by
    rintro x ⟨v,rfl⟩
    change Z (R (R v)) ∈ L
    rw [hLe]
    refine ⟨?_,hrzRR v⟩
    have h := hab v
    rw [hprP,zero_add,smul_add] at h
    have h' : (2:K) • Z (R (R v)) =
        -(R (P (P v)))- (2:K) • R (Z (R v)) := by
      calc
        _ = (R (P (P v)) + ((2:K) • Z (R (R v)) + (2:K) • R (Z (R v)))) -
              R (P (P v)) - (2:K) • R (Z (R v)) := by abel
        _ = _ := by rw [h]; abel
    apply ((LinearMap.range R).smul_mem_iff (by norm_num : (2:K)≠0)).mp
    rw [h']
    exact (LinearMap.range R).sub_mem
      ((LinearMap.range R).neg_mem ⟨P (P v),rfl⟩)
      ((LinearMap.range R).smul_mem 2 ⟨Z (R v),rfl⟩)
  have hzKill := kills_on_line Z hZ L hLd hzStable
  have hpos : 0 < Module.finrank K L := by omega
  obtain ⟨w,hw⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hpos
  have hw' : (w:W)≠0 := fun h => hw (Subtype.ext h)
  refine ⟨w,hw',hzKill w w.property,hpKill w w.property,?_⟩
  let x : W := w.val
  have hm : x∈L := w.property
  have hm' : x∈LinearMap.range R ⊓ LinearMap.ker R := hLe ▸ hm
  exact hm'.2

-- #print axioms rank_le_two_cube_zero
-- #print axioms square_range_line
-- #print axioms common_kernel_R_square_ne_zero

end RankFiveHalfRoot
