import RankFiveHalfRootRank
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Span.Basic

/-! UNCOMPILED. The R=0 branch, with a rank-one trace-moment interface.
The moment hypotheses are scalar trace equalities, not annihilator
hypotheses; the remaining trace-pencil source must derive them. -/
namespace RankFiveHalfRoot
open LinearMap Submodule
variable {K W : Type*} [Field K] [CharZero K]
  [AddCommGroup W] [Module K W] [FiniteDimensional K W]

theorem invariant_nilpotent_kernel (Z : Module.End K W) (hZ : Z^4=0)
    (L : Submodule K W) (hpos : 0<Module.finrank K L)
    (hstable : ∀ v∈L,Z v∈L) : ∃ v : W,v∈L ∧ v≠0 ∧ Z v=0 := by
  obtain ⟨x,hx⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hpos
  have hx' : (x:W)≠0 := fun h=>hx (Subtype.ext h)
  have h := congrArg (fun f : Module.End K W=>f (x:W)) hZ
  have hz : Z (Z (Z (Z x)))=0 := by simpa [pow_succ,mul_apply_eq_comp] using h
  have hz1 := hstable x x.property
  have hz2 := hstable (Z x) hz1
  have hz3 := hstable (Z (Z x)) hz2
  by_cases h3 : Z (Z (Z x))=0
  · by_cases h2 : Z (Z x)=0
    · by_cases h1 : Z x=0
      · exact ⟨x,x.property,hx',h1⟩
      · exact ⟨Z x,hz1,h1,h2⟩
    · exact ⟨Z (Z x),hz2,h2,h3⟩
  · exact ⟨Z (Z (Z x)),hz3,h3,hz⟩

/-- Factorisation of an actual rank-one endomorphism into a vector and a
linear functional; the functional is the native coordinate on its range. -/
theorem rank_one_factor (P : Module.End K W) (hP : imageRank P=1) :
    ∃ p : W, p≠0 ∧ ∃ ψ : W→ₗ[K] K,P=ψ.smulRight p := by
  have hpos : 0<Module.finrank K (LinearMap.range P) := by
    change 0 < imageRank P
    omega
  obtain ⟨v,hv⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hpos
  let p : W := v.val
  have hp : p≠0 := fun h=>hv (Subtype.ext h)
  have hr := eq_span_singleton_of_mem_of_finrank_eq_one hP v.property hp
  let f : W→ₗ[K] Submodule.span K {p} :=
    LinearMap.codRestrict _ P (by intro x; rw [←hr]; exact ⟨x,rfl⟩)
  let ψ : W→ₗ[K] K := (LinearEquiv.coord K W p hp).toLinearMap.comp f
  refine ⟨p,hp,ψ,?_⟩
  ext x
  change P x = (LinearEquiv.coord K W p hp (f x)) • p
  exact (LinearEquiv.coord_apply_smul K W p hp (f x)).symm

theorem rank_one_trace_moment (Z P : Module.End K W)
    (p : W) (ψ : W→ₗ[K] K) (hP : P=ψ.smulRight p) (k : ℕ) :
    LinearMap.trace K W (Z^k*P)=ψ ((Z^k) p) := by
  have he : Z^k*P=ψ.smulRight ((Z^k) p) := by
    ext x
    rw [hP]
    change (Z^k) (ψ x • p)=ψ x • (Z^k) p
    exact map_smul _ _ _
  rw [he,LinearMap.trace_smulRight]

/-- Only k=0,1,2,3 moments and fourth nilpotence are needed. -/
theorem common_kernel_rank_one (Z P : Module.End K W)
    (hZ : Z^4=0) (hP : imageRank P=1)
    (ht : ∀ k<4, LinearMap.trace K W (Z^k*P)=0) :
    ∃ v : W,v≠0 ∧ Z v=0 ∧ P v=0 := by
  obtain ⟨p,hp,ψ,hψ⟩ := rank_one_factor P hP
  have hz : Z (Z (Z (Z p)))=0 := by
    have h := congrArg (fun f : Module.End K W=>f p) hZ
    simpa [pow_succ,mul_apply_eq_comp] using h
  have hψk (k : ℕ) (hk : k<4) : ψ ((Z^k) p)=0 := by
    rw [←rank_one_trace_moment Z P p ψ hψ]
    exact ht k hk
  have hk0 : P p=0 := by
    have h := hψk 0 (by decide)
    rw [hψ]
    simpa [LinearMap.smulRight_apply] using congrArg (fun c : K=>c • p) h
  have hk1 : P (Z p)=0 := by
    have h := hψk 1 (by decide)
    rw [hψ]
    simpa [LinearMap.smulRight_apply] using congrArg (fun c : K=>c • p) h
  have hk2 : P (Z (Z p))=0 := by
    have h := hψk 2 (by decide)
    rw [hψ]
    simpa [pow_succ,mul_apply_eq_comp,LinearMap.smulRight_apply] using congrArg (fun c : K=>c • p) h
  have hk3 : P (Z (Z (Z p)))=0 := by
    have h := hψk 3 (by decide)
    rw [hψ]
    simpa [pow_succ,mul_apply_eq_comp,LinearMap.smulRight_apply] using congrArg (fun c : K=>c • p) h
  by_cases h3 : Z (Z (Z p))=0
  · by_cases h2 : Z (Z p)=0
    · by_cases h1 : Z p=0
      · exact ⟨p,hp,h1,hk0⟩
      · exact ⟨Z p,h1,h2,hk1⟩
    · exact ⟨Z (Z p),h2,h3,hk2⟩
  · exact ⟨Z (Z (Z p)),h3,hz,hk3⟩

/-- Direct R=0 case (valid in dimensions 1 to 4). No classification of
nilpotent matrix spaces. -/
theorem common_kernel_R_zero (Z P : Module.End K W)
    (hd0 : 0<Module.finrank K W) (hd : Module.finrank K W≤4)
    (hZ : Z^4=0) (hP : P^3=0)
    (hrel : Z*P*P+P*Z*P=0)
    (ht : imageRank P=1 → ∀ k<4,LinearMap.trace K W (Z^k*P)=0) :
    ∃ v : W,v≠0 ∧ Z v=0 ∧ P v=0 := by
  by_cases hp0 : P=0
  · obtain ⟨v,_,hv,hvz⟩ := invariant_nilpotent_kernel Z hZ ⊤
      (by simpa using hd0) (fun _ _=>Submodule.mem_top)
    exact ⟨v,hv,hvz,by simp [hp0]⟩
  have hpPos := rank_pos_of_ne_zero P hp0
  have hpLe := rank_le_two_cube_zero P hd hP
  by_cases hp1 : imageRank P=1
  · exact common_kernel_rank_one Z P hZ hp1 (ht hp1)
  have hp2 : imageRank P=2 := by omega
  have hrel' (v : W) : Z (P (P v))+P (Z (P v))=0 := by
    have h := congrArg (fun f : Module.End K W=>f v) hrel
    simpa [mul_apply_eq_comp] using h
  by_cases hpSq : P*P=0
  · have hpSq' (v : W) : P (P v)=0 := by
      have h := congrArg (fun f : Module.End K W=>f v) hpSq
      simpa [mul_apply_eq_comp] using h
    have hrk : LinearMap.range P≤LinearMap.ker P := by
      rintro x ⟨v,rfl⟩
      exact hpSq' v
    have hdim := P.finrank_range_add_finrank_ker
    change imageRank P+Module.finrank K (LinearMap.ker P)=Module.finrank K W at hdim
    have hrk' : LinearMap.range P=LinearMap.ker P :=
      Submodule.eq_of_le_of_finrank_le hrk (by change Module.finrank K (LinearMap.ker P) ≤ imageRank P; omega)
    have hstable : ∀x∈LinearMap.range P, Z x∈LinearMap.range P := by
      rintro x ⟨v,rfl⟩
      rw [hrk']
      change P (Z (P v))=0
      simpa [hpSq' v] using hrel' v
    obtain ⟨v,hv,hne,hz⟩ := invariant_nilpotent_kernel Z hZ (LinearMap.range P) hpPos hstable
    exact ⟨v,hne,hz,hrk hv⟩
  · obtain ⟨hline,heq⟩ := square_range_line P hd hP hpSq
    have hp3' (v : W) : P (P (P v))=0 := by
      have h := congrArg (fun f : Module.End K W=>f v) hP
      simpa [pow_succ,mul_apply_eq_comp] using h
    have hstable : ∀x∈LinearMap.range (P*P),Z x∈LinearMap.range (P*P) := by
      rintro x ⟨v,rfl⟩
      change Z (P (P v))∈LinearMap.range (P*P)
      rw [heq]
      constructor
      · refine ⟨-Z (P v),?_⟩
        rw [map_neg]
        have h := hrel' v
        calc
          -P (Z (P v)) = Z (P (P v))+P (Z (P v))-P (Z (P v)) := by rw [h]; simp
          _ = Z (P (P v)) := by abel
      · change P (Z (P (P v)))=0
        simpa [hp3' v] using hrel' (P v)
    obtain ⟨v,hv,hne,hz⟩ := invariant_nilpotent_kernel Z hZ
      (LinearMap.range (P*P)) (by omega) hstable
    exact ⟨v,hne,hz,(square_range_le_inf P hP hv).2⟩

-- #print axioms rank_one_factor
-- #print axioms rank_one_trace_moment
-- #print axioms common_kernel_R_zero
end RankFiveHalfRoot
