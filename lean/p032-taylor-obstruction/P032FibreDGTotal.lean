/-
  P032 candidate, UNCOMPILED. The signed totalization of the bigraded
  ordinary free resolution. Internal degree plus resolution index is the
  homological degree; the sign is essential for a DG H-module.
-/
module
public import P032FibreBigrading

@[expose] public section
noncomputable section
namespace P032Taylor.FibreKoszul
open P032Taylor.Strands

variable (k : Type) [Field k]

def signCoefficient (d : ℕ) : k := (-1 : k)^d

theorem sign_square (d : ℕ) : signCoefficient k d*signCoefficient k d=1 := by
  unfold signCoefficient
  rw [← mul_pow]
  simp

def twistC (n offset : ℕ) (f : Cn k n) : Cn k n := by
  refine ⟨fun w => signCoefficient k (offset+wordDegree w)*f.val w,?_,?_⟩
  · intro w hw
    simp [f.property.1 w hw]
  · intro l r
    change signCoefficient k (offset+wordDegree (l++0::1::r))*f.val (l++0::1::r) =
      signCoefficient k (offset+wordDegree (l++1::0::r))*f.val (l++1::0::r)
    rw [wordDegree_swap,f.property.2 l r]

@[simp] theorem twistC_apply (n off : ℕ) (f : Cn k n) (w : List (Fin 6)) :
    (twistC k n off f).val w=signCoefficient k (off+wordDegree w)*f.val w := rfl

theorem twistC_twice (n off : ℕ) (f : Cn k n) :
    twistC k n off (twistC k n off f)=f := by
  apply Subtype.ext
  funext w
  simp only [twistC_apply,← mul_assoc,sign_square,one_mul]

def twistF (n : ℕ) (v : F k n) : F k n :=
  (twistC k n 0 v.1, fun i => twistC k n (letterDegree i) (v.2.1 i),
   twistC k n 2 v.2.2)

theorem twistF_twice (n : ℕ) (v : F k n) : twistF k n (twistF k n v)=v := by
  apply Prod.ext
  · exact twistC_twice k n 0 _
  · apply Prod.ext
    · funext i
      exact twistC_twice k n (letterDegree i) _
    · exact twistC_twice k n 2 _

theorem twistF_surjective (n : ℕ) : Function.Surjective (twistF k n) :=
  fun v => ⟨twistF k n v,twistF_twice k n v⟩

theorem twistF_injective (n : ℕ) : Function.Injective (twistF k n) := by
  intro v w h
  simpa [twistF_twice] using congrArg (twistF k n) h

theorem twist_zero (n : ℕ) : twistF k n 0=0 := by
  apply Prod.ext
  · apply Subtype.ext; funext w; simp [twistF]
  · apply Prod.ext
    · funext i; apply Subtype.ext; funext w; simp [twistF]
    · apply Subtype.ext; funext w; simp [twistF]

theorem boundary_twist (n : ℕ) (v : F k (n+1)) :
    boundary k n (twistF k (n+1) v)=twistF k n (boundary k n v) := by
  apply Prod.ext
  · apply Subtype.ext
    funext w
    simp [boundary,twistF]
  · apply Prod.ext
    · funext i
      apply Subtype.ext
      funext w
      change signCoefficient k (0+wordDegree (i::w))*v.1.val (i::w) =
        signCoefficient k (letterDegree i+wordDegree w)*v.1.val (i::w)
      simp
    · apply Subtype.ext
      funext w
      change signCoefficient k (letterDegree 0+wordDegree (1::w)) *
          (v.2.1 0).val (1::w) -
        signCoefficient k (letterDegree 1+wordDegree (0::w)) *
          (v.2.1 1).val (0::w) =
        signCoefficient k (2+wordDegree w) *
          ((v.2.1 0).val (1::w)-(v.2.1 1).val (0::w))
      simp [← Nat.add_assoc,mul_sub]

def dgBoundary (n : ℕ) (v : F k (n+1)) : F k n :=
  boundary k n (twistF k (n+1) v)

theorem dgBoundary_zero_iff (n : ℕ) (v : F k (n+1)) :
    dgBoundary k n v=0 ↔ boundary k n v=0 := by
  unfold dgBoundary
  rw [boundary_twist]
  constructor
  · intro h
    apply twistF_injective k n
    simpa [twist_zero] using h
  · intro h
    rw [h,twist_zero]

theorem dgBoundary_exact (n : ℕ) :
    Function.Exact (dgBoundary k (n+1)) (dgBoundary k n) := by
  intro v
  rw [dgBoundary_zero_iff]
  constructor
  · intro h
    obtain ⟨u,hu⟩ := (boundary_exact k n v).mp h
    exact ⟨twistF k (n+2) u,by simp [dgBoundary,twistF_twice,hu]⟩
  · rintro ⟨u,rfl⟩
    exact (boundary_exact k n _).mpr ⟨twistF k (n+2) u,rfl⟩

theorem dgBoundary_aug_exact :
    Function.Exact (dgBoundary k 0) (augmentation k) := by
  intro v
  constructor
  · intro h
    obtain ⟨u,hu⟩ := (augmentation_exact k v).mp h
    exact ⟨twistF k 1 u,by simp [dgBoundary,twistF_twice,hu]⟩
  · rintro ⟨u,rfl⟩
    exact (augmentation_exact k _).mpr ⟨twistF k 1 u,rfl⟩

theorem twist_internal {n d : ℕ} {v : F k n} (hv : internalF k n d v) :
    twistF k n v=signCoefficient k d • v := by
  obtain ⟨h0,h1,h2⟩ := hv
  apply Prod.ext
  · apply Subtype.ext
    funext w
    by_cases h : wordDegree w=d <;> simp [twistF,twistC_apply,h,h0 w]
  · apply Prod.ext
    · funext i
      apply Subtype.ext
      funext w
      by_cases h : letterDegree i+wordDegree w=d <;> simp [twistF,twistC_apply,h,h1 i w]
    · apply Subtype.ext
      funext w
      by_cases h : 2+wordDegree w=d <;> simp [twistF,twistC_apply,h,h2 w]

theorem boundary_scalar (n : ℕ) (r : k) (v : F k (n+1)) :
    boundary k n (r•v)=r•boundary k n v := by
  apply Prod.ext
  · simp [boundary]
  · apply Prod.ext <;> simp [boundary,map_smul]

theorem action_comm_scalar (n : ℕ) (r : k) (h : H k) (v : F k n) :
    h • (r • v)=r • (h • v) := by
  apply Prod.ext
  · simp only [Rep.smul_first,Prod.smul_fst]; module
  · apply Prod.ext
    · funext i
      simp only [Rep.smul_middle,Prod.smul_fst,Prod.smul_snd,Pi.smul_apply]; module
    · simp only [Rep.smul_last,Prod.smul_fst,Prod.smul_snd,Pi.smul_apply]; module

theorem twist_add (n : ℕ) (v w : F k n) :
    twistF k n (v+w)=twistF k n v+twistF k n w := by
  apply Prod.ext
  · apply Subtype.ext; funext l; simp [twistF,mul_add]
  · apply Prod.ext
    · funext i; apply Subtype.ext; funext l; simp [twistF,mul_add]
    · apply Subtype.ext; funext l; simp [twistF,mul_add]

theorem twist_smul (n : ℕ) (a : k) (v : F k n) :
    twistF k n (a•v)=a•twistF k n v := by
  apply Prod.ext
  · apply Subtype.ext; funext l; simp [twistF,smul_eq_mul]; ring1
  · apply Prod.ext
    · funext i; apply Subtype.ext; funext l; simp [twistF,smul_eq_mul]; ring1
    · apply Subtype.ext; funext l; simp [twistF,smul_eq_mul]; ring1

def dgBoundaryLinear (n : ℕ) : F k (n+1) →ₗ[k] F k n where
  toFun := dgBoundary k n
  map_add' v w := by simp [dgBoundary,twist_add,map_add]
  map_smul' a v := by simp [dgBoundary,twist_smul,boundary_scalar]

theorem twist_weight {n w : ℕ} {v : F k n} (hv : weightPart k n w v) :
    weightPart k n w (twistF k n v) := by
  refine ⟨?_,?_,?_⟩
  · intro h
    apply Subtype.ext; funext l
    simp [twistF,hv.1 h]
  · intro h
    funext i
    apply Subtype.ext; funext l
    simp [twistF,hv.2.1 h]
  · intro h
    apply Subtype.ext; funext l
    simp [twistF,hv.2.2 h]

theorem twist_preserves_internal {n d : ℕ} {v : F k n}
    (hv : internalF k n d v) : internalF k n d (twistF k n v) := by
  refine ⟨?_,?_,?_⟩
  · intro w h; simp [twistF,hv.1 w h]
  · intro i w h; simp [twistF,hv.2.1 i w h]
  · intro w h; simp [twistF,hv.2.2 w h]

theorem dgBoundary_weight (n w : ℕ) (v : F k (n+1))
    (h : weightPart k (n+1) w v) : weightPart k n w (dgBoundary k n v) :=
  boundary_preserves_weight k n w _ (twist_weight k h)

theorem dgBoundary_internal (n d : ℕ) (v : F k (n+1))
    (h : internalF k (n+1) d v) : internalF k n d (dgBoundary k n v) :=
  boundary_internal k n d _ (twist_preserves_internal k h)

theorem dgBoundary_minimal (n : ℕ) (v : F k (n+1)) :
    dgBoundary k n v ∈ Submodule.span (H k)
      {z : F k n | ∃ h : H k, h.scalar=0 ∧ ∃ u : F k n, z=h•u} :=
  boundary_minimal k n (twistF k (n+1) v)

/-- The graded Leibniz sign for the H-module (H has zero differential).
    Total homological degree is n+internal degree. -/
theorem dgBoundary_signed {n d e : ℕ} {h : H k} {v : F k (n+1)}
    (hh : homPart d h) (hv : internalF k (n+1) e v) :
    dgBoundary k n (h•v)=signCoefficient k d • (h • dgBoundary k n v) := by
  unfold dgBoundary
  rw [twist_internal k (internal_action k hh hv),twist_internal k hv,
    boundary_scalar,boundary_scalar,map_smul,action_comm_scalar]
  simp [signCoefficient,pow_add,mul_smul]

end P032Taylor.FibreKoszul
