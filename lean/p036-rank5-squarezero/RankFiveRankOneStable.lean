import RankFiveRankOneFamily
import RankFiveGeneralNil
import RankFiveEigenline

namespace RankFiveRankOneStable
open RankFiveRankOneCore RankFiveRankOneFamily RankFiveGeneralNil
open RankFiveSuttlesBridge
variable {K U W:Type*} [Field K] [AddCommGroup U] [Module K U]
  [AddCommGroup W] [Module K W]

theorem tensor_image (T:Module.End K W) (z:W)
    (h:∀w,T w∈Line (K:=K) z)
    (ht:∃φ:W →ₗ[K] K,∃y:W,T=rankOne φ y) :
    ∃φ:W →ₗ[K] K,T=rankOne φ z := by
  obtain ⟨ψ,y,he⟩:=ht
  by_cases hψ:ψ=0
  · refine ⟨0,?_⟩
    rw [he,hψ]
    ext w; simp [rankOne]
  obtain ⟨x,hx⟩:=exists_nonzero_apply ψ hψ
  have hy:y∈Line (K:=K) z := by
    apply scalar_cancel_line hx
    simpa [he,rankOne] using h x
  obtain ⟨c,rfl⟩:=Submodule.mem_span_singleton.mp hy
  refine ⟨c • ψ,?_⟩
  rw [he]
  ext w
  simp [rankOne,smul_smul,smul_eq_mul,mul_comm]

theorem tensor_kernel (T:Module.End K W) (φ:W →ₗ[K] K) (hφ:φ≠0)
    (h:∀w,φ w=0 → T w=0) : ∃z:W,T=rankOne φ z := by
  obtain ⟨x,hx⟩:=exists_nonzero_apply φ hφ
  refine ⟨(φ x)⁻¹ • T x,?_⟩
  ext w
  have hh:φ (w-(φ w/φ x) • x)=0 := by
    simp [map_sub,map_smul,smul_eq_mul]
    field_simp <;> ring
  have hp:=h _ hh
  rw [map_sub,map_smul,sub_eq_zero] at hp
  simpa [rankOne,smul_smul,div_eq_mul_inv] using hp

theorem nil_tensor (φ:W →ₗ[K] K) (z:W) (h:rankOne φ z ^ 4=0) : φ z=0 := by
  by_cases hz:z=0
  · simp [hz]
  have hh:=congrArg (fun A:Module.End K W=>A z) h
  have hp : (φ z)^4 • z=0 := by
    simpa [pow_succ,Module.End.mul_apply,rankOne,map_smul,smul_eq_mul,smul_smul,
      mul_assoc] using hh
  exact eq_zero_of_pow_eq_zero ((smul_eq_zero.mp hp).resolve_right hz)

def Orbit (B:Module.End K W) (z:W) : Submodule K W :=
  Submodule.span K {z,B z,B (B z),B (B (B z))}

theorem orbit_stable (B:Module.End K W) (z:W) (q2 q1 q0:K)
    (hTwo:(2:K)≠0) (hF:F B q2 q1 q0 z=0) :
    ∀v∈Orbit B z,B v∈Orbit B z := by
  let S:=Orbit B z
  have hz0:z∈S:=Submodule.subset_span (by simp)
  have hz1:B z∈S:=Submodule.subset_span (by simp)
  have hz2:B (B z)∈S:=Submodule.subset_span (by simp)
  have hz3:B (B (B z))∈S:=Submodule.subset_span (by simp)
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
  intro v hv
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

theorem orbit_killed (B:Module.End K W) (φ:W →ₗ[K] K) (z:W) (q2 q1 q0:K)
    (hTwo:(2:K)≠0) (hz:z≠0) (hφ:φ z=0)
    (h:∀t:K,F (D B φ z t) q2 q1 q0 z=0) :
    Orbit B z≤LinearMap.ker φ := by
  obtain ⟨h0,h1,h2,h3⟩:=orbit_annihilated B φ z q2 q1 q0 hTwo hz hφ h
  apply Submodule.span_le.mpr
  intro x hx
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
  rcases hx with rfl|rfl|rfl|rfl
  · exact hφ
  · exact h1
  · exact h2
  · exact h3

/-- Actual rank-one family has a nonzero B-stable common-kernel
subspace under the universal cubic delta relation. -/
theorem stable_joint_kernel (E:Module.End K U) (a:U) (B:Module.End K W)
    (A:U →ₗ[K] Module.End K W) (q2 q1 q0:K)
    (hTwo:(2:K)≠0) (hNil:∀u,A u ^ 4=0)
    (h:∀u,deltaOp E a B A q2 q1 q0 u=0)
    (ht:∀u,∃φ:W →ₗ[K] K,∃z:W,A u=rankOne φ z)
    (hn:∃u,A u≠0) :
    ∃z:W,z≠0 ∧ (∀u,∀w∈Orbit B z,A u w=0) ∧
      (∀w∈Orbit B z,B w∈Orbit B z) := by
  rcases common_image_or_kernel A ht hn with ⟨z,hz,hImg⟩|⟨φ,hφ,hKer⟩
  · have hTensor:∀u,∃ψ:W →ₗ[K] K,A u=rankOne ψ z :=
      fun u=>tensor_image (A u) z (hImg u) (ht u)
    have hj:∀u,A u z=0 := by
      intro u
      obtain ⟨ψ,he⟩:=hTensor u
      have hh:rankOne ψ z ^ 4=0 := by rw [←he]; exact hNil u
      simp [he,rankOne,nil_tensor ψ z hh]
    have hF:=joint_kernel_F E a B A q2 q1 q0 h z hj
    have hB:F B q2 q1 q0 z=0 := by simpa using hF 0 0
    refine ⟨z,hz,?_,orbit_stable B z q2 q1 q0 hTwo hB⟩
    intro u w hw
    obtain ⟨ψ,he⟩:=hTensor u
    have hh:rankOne ψ z ^ 4=0 := by rw [←he]; exact hNil u
    have hψ := nil_tensor ψ z hh
    have hk:Orbit B z≤LinearMap.ker ψ := orbit_killed B ψ z q2 q1 q0 hTwo hz hψ
      (fun t=>by simpa [D,he] using hF u t)
    have h0:ψ w=0:=hk hw
    simp [he,rankOne,h0]
  · obtain ⟨u0,hu0⟩:=hn
    obtain ⟨z,he⟩:=tensor_kernel (A u0) φ hφ (hKer u0)
    have hz:z≠0 := by
      intro hz; apply hu0; rw [he,hz]; ext w; simp [rankOne]
    have hh:rankOne φ z ^ 4=0 := by rw [←he]; exact hNil u0
    have hφz:=nil_tensor φ z hh
    have hj:∀u,A u z=0 := fun u=>hKer u z hφz
    have hF:=joint_kernel_F E a B A q2 q1 q0 h z hj
    have hB:F B q2 q1 q0 z=0 := by simpa using hF 0 0
    have hk:Orbit B z≤LinearMap.ker φ := orbit_killed B φ z q2 q1 q0 hTwo hz hφz
      (fun t=>by simpa [D,he] using hF u0 t)
    exact ⟨z,hz,fun u w hw=>hKer u w (hk hw),orbit_stable B z q2 q1 q0 hTwo hB⟩

/-- A genuine common eigenline in the joint kernel over the algebraic
closure, including the zero pencil. -/
theorem common_eigenline [IsAlgClosed K] [FiniteDimensional K W] [Nontrivial W]
    (E:Module.End K U) (a:U) (B:Module.End K W)
    (A:U →ₗ[K] Module.End K W) (q2 q1 q0:K)
    (hTwo:(2:K)≠0) (hNil:∀u,A u ^ 4=0)
    (h:∀u,deltaOp E a B A q2 q1 q0 u=0)
    (ht:∀u,∃φ:W →ₗ[K] K,∃z:W,A u=rankOne φ z) :
    ∃w:W,w≠0 ∧ (∀u,A u w=0) ∧ ∃lam:K,B w=lam • w := by
  by_cases hzero:∀u,A u=0
  · obtain ⟨lam,hlam⟩:=B.exists_eigenvalue
    obtain ⟨z,hz⟩:=hlam.exists_hasEigenvector
    exact ⟨z,(Module.End.hasEigenvector_iff.mp hz).2,fun u=>by simp [hzero u],lam,hz.apply_eq_smul⟩
  · push_neg at hzero
    obtain ⟨z,hz,hj,hstable⟩:=stable_joint_kernel E a B A q2 q1 q0 hTwo hNil h ht hzero
    let S:=Orbit B z
    let v:S:=⟨z,Submodule.subset_span (by simp [S,Orbit])⟩
    have hv:v≠0:=fun h=>hz (congrArg Subtype.val h)
    letI : Nontrivial S:=⟨⟨v,0,hv⟩⟩
    let B':Module.End K S:=B.restrict hstable
    obtain ⟨lam,hlam⟩:=B'.exists_eigenvalue
    obtain ⟨x,hx⟩:=hlam.exists_hasEigenvector
    refine ⟨x.1,?_,fun u=>hj u x.1 x.2,lam,?_⟩
    · intro he; exact (Module.End.hasEigenvector_iff.mp hx).2 (Subtype.ext he)
    · exact congrArg Subtype.val hx.apply_eq_smul

#print axioms tensor_image
#print axioms tensor_kernel
#print axioms nil_tensor
#print axioms orbit_stable
#print axioms stable_joint_kernel
#print axioms common_eigenline
end RankFiveRankOneStable
