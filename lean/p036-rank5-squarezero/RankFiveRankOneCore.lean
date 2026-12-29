import RankFiveSuttlesBridge
import Mathlib.Tactic.Module
import Mathlib.Tactic.LinearCombination

namespace RankFiveRankOneCore
open RankFiveSuttlesBridge RankFiveCubicCoefficient
variable {K W:Type*} [Field K] [AddCommGroup W] [Module K W]

def rankOne (φ:W →ₗ[K] K) (z:W) : Module.End K W where
  toFun w:=φ w • z
  map_add' x y := by simp [map_add,add_smul]
  map_smul' c x := by simp [map_smul,smul_smul,smul_eq_mul]

def F (B:Module.End K W) (q2 q1 q0:K) := Q B q2 q1 q0*((2:K) • B-1)
def fEval (B:Module.End K W) (z:W) (q2 q1 q0:K) :=
  (2:K) • B (B (B (B z)))+(2*q2-1) • B (B (B z))+
    (2*q1-q2) • B (B z)+(2*q0-q1) • B z-q0 • z

theorem F_eval (B:Module.End K W) (z:W) (q2 q1 q0:K) :
    F B q2 q1 q0 z=fEval B z q2 q1 q0 := by
  simp only [F,Q,fEval,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,
    LinearMap.sub_apply,LinearMap.smul_apply,map_add,map_sub,map_smul]
  module

def D (B:Module.End K W) (φ:W →ₗ[K] K) (z:W) (t:K) : Module.End K W :=
  B+t • rankOne φ z

theorem orbit1 (B:Module.End K W) (φ:W →ₗ[K] K) (z:W) (t:K) (h:φ z=0) :
    D B φ z t z=B z := by simp [D,rankOne,h]
theorem orbit2 (B:Module.End K W) (φ:W →ₗ[K] K) (z:W) (t:K) (h:φ z=0) :
    D B φ z t (D B φ z t z)=B (B z)+(t*φ (B z)) • z := by
  rw [orbit1 B φ z t h]
  simp [D,rankOne,smul_smul]

theorem orbit3 (B:Module.End K W) (φ:W →ₗ[K] K) (z:W) (t:K) (h:φ z=0) :
    D B φ z t (D B φ z t (D B φ z t z))=
      B (B (B z))+t • (φ (B z) • B z+φ (B (B z)) • z) := by
  rw [orbit2 B φ z t h]
  simp [D,rankOne,map_add,map_smul,h,smul_add,smul_smul] <;> module

theorem orbit4 (B:Module.End K W) (φ:W →ₗ[K] K) (z:W) (t:K) (h:φ z=0) :
    D B φ z t (D B φ z t (D B φ z t (D B φ z t z)))=
      B (B (B (B z)))+t • (φ (B z) • B (B z)+φ (B (B z)) • B z+
        φ (B (B (B z))) • z)+(t^2*(φ (B z))^2) • z := by
  rw [orbit3 B φ z t h]
  simp [D,rankOne,map_add,map_smul,h,smul_add,smul_smul] <;> module

def g1 (B:Module.End K W) (φ:W →ₗ[K] K) (z:W) (q2 q1:K) :=
  (2:K) • (φ (B z) • B (B z)+φ (B (B z)) • B z+φ (B (B (B z))) • z)+
    (2*q2-1) • (φ (B z) • B z+φ (B (B z)) • z)+((2*q1-q2)*φ (B z)) • z

def g2 (B:Module.End K W) (φ:W →ₗ[K] K) (z:W) :=
  (2*(φ (B z))^2:K) • z

theorem f_expand (B:Module.End K W) (φ:W →ₗ[K] K) (z:W)
    (q2 q1 q0 t:K) (hz:φ z=0) :
    F (D B φ z t) q2 q1 q0 z =
      F B q2 q1 q0 z+t • g1 B φ z q2 q1+t^2 • g2 B φ z := by
  rw [F_eval,F_eval]
  unfold fEval
  rw [orbit4 B φ z t hz,orbit3 B φ z t hz,orbit2 B φ z t hz,orbit1 B φ z t hz]
  unfold g1 g2
  module

/-- All three values φ(B^j z) vanish, derived from three actual
evaluations t=0,±1. No determinant or infinite-field assumption. -/
theorem orbit_annihilated (B:Module.End K W) (φ:W →ₗ[K] K) (z:W)
    (q2 q1 q0:K) (hTwo:(2:K)≠0) (hz:z≠0) (hφ:φ z=0)
    (h:∀t:K,F (D B φ z t) q2 q1 q0 z=0) :
    F B q2 q1 q0 z=0 ∧ φ (B z)=0 ∧ φ (B (B z))=0 ∧ φ (B (B (B z)))=0 := by
  have hAll:∀t:K,F B q2 q1 q0 z+t • g1 B φ z q2 q1+t^2 • g2 B φ z=0 := by
    intro t; rw [←f_expand B φ z q2 q1 q0 t hφ,h]
  have h0:F B q2 q1 q0 z=0 := by simpa using hAll 0
  have hplus:=hAll 1
  have hminus:=hAll (-1)
  have h2:(2:K) • g2 B φ z=0 := by
    calc
      _=(F B q2 q1 q0 z+(1:K) • g1 B φ z q2 q1+(1:K)^2 • g2 B φ z)+
        (F B q2 q1 q0 z+(-1:K) • g1 B φ z q2 q1+(-1:K)^2 • g2 B φ z) := by
        rw [h0]; module
      _=0 := by rw [hplus,hminus,add_zero]
  have h2':g2 B φ z=0 := (smul_eq_zero.mp h2).resolve_left hTwo
  have hf1:φ (B z)=0 := by
    have hh:2*(φ (B z))^2=0 := (smul_eq_zero.mp h2').resolve_right hz
    exact (mul_eq_zero.mp (by simpa [pow_two] using (mul_eq_zero.mp hh).resolve_left hTwo)).elim id id
  have h1:g1 B φ z q2 q1=0 := by simpa [h0,h2'] using hplus
  have hh : (2*φ (B (B z)):K) • B z+
      (2*φ (B (B (B z)))+(2*q2-1)*φ (B (B z))) • z=0 := by
    calc
      _=g1 B φ z q2 q1 := by simp [g1,hf1] <;> module
      _=0 := h1
  have h2s:=congrArg (fun w=>φ (B w)) hh
  have hf2:φ (B (B z))=0 := by
    simpa [map_add,map_smul,smul_eq_mul,hf1,hTwo] using h2s
  have hf3:φ (B (B (B z)))=0 := by
    have h3:(2*φ (B (B (B z))):K) • z=0 := by simpa [hf2] using hh
    exact (mul_eq_zero.mp ((smul_eq_zero.mp h3).resolve_right hz)).resolve_left hTwo
  exact ⟨h0,hf1,hf2,hf3⟩

/-- The whole finite cyclic subspace lies in ker φ, is B-stable and
contains the nonzero image generator. -/
theorem rank_one_cyclic_space (B:Module.End K W) (φ:W →ₗ[K] K) (z:W)
    (q2 q1 q0:K) (hTwo:(2:K)≠0) (hz:z≠0) (hφ:φ z=0)
    (h:∀t:K,F (D B φ z t) q2 q1 q0 z=0) :
    ∃S:Submodule K W,z∈S ∧ S≤LinearMap.ker φ ∧ ∀v∈S,B v∈S := by
  obtain ⟨h0,h1,h2,h3⟩:=orbit_annihilated B φ z q2 q1 q0 hTwo hz hφ h
  let S:=Submodule.span K {z,B z,B (B z),B (B (B z))}
  have hz0:z∈S := Submodule.subset_span (by simp)
  have hz1:B z∈S := Submodule.subset_span (by simp)
  have hz2:B (B z)∈S := Submodule.subset_span (by simp)
  have hz3:B (B (B z))∈S := Submodule.subset_span (by simp)
  have hF:=h0
  rw [F_eval] at hF
  have hz4:B (B (B (B z)))∈S := by
    have he:(2:K) • B (B (B (B z)))=
        -((2*q2-1) • B (B (B z))+(2*q1-q2) • B (B z)+(2*q0-q1) • B z-q0 • z) := by
      apply eq_neg_iff_add_eq_zero.mpr
      calc
        _=fEval B z q2 q1 q0 := by unfold fEval; module
        _=0 := hF
    have hh:=S.smul_mem (2:K)⁻¹ (S.neg_mem (S.sub_mem
      (S.add_mem (S.add_mem (S.smul_mem (2*q2-1) hz3) (S.smul_mem (2*q1-q2) hz2)) (S.smul_mem (2*q0-q1) hz1))
        (S.smul_mem q0 hz0)))
    rw [←he] at hh
    simpa [smul_smul,hTwo] using hh
  refine ⟨S,hz0,?_,?_⟩
  · apply Submodule.span_le.mpr
    intro x hx
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
    rcases hx with rfl|rfl|rfl|rfl
    · exact hφ
    · exact h1
    · exact h2
    · exact h3
  · intro v hv
    induction hv using Submodule.span_induction with
    | mem x hx =>
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
      rcases hx with rfl|rfl|rfl|rfl
      · exact hz1
      · exact hz2
      · exact hz3
      · exact hz4
    | zero => simpa using S.zero_mem
    | add x y hx hy ihx ihy => simpa only [map_add] using S.add_mem ihx ihy
    | smul r x hx ih => simpa only [map_smul] using S.smul_mem r ih

#print axioms F_eval
#print axioms orbit4
#print axioms orbit_annihilated
#print axioms rank_one_cyclic_space
end RankFiveRankOneCore
