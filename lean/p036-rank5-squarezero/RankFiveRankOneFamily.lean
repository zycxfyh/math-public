import RankFiveRankOneCore
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Tactic.FieldSimp
import Lean.Elab.Tactic.Omega

namespace RankFiveRankOneFamily
open RankFiveRankOneCore
variable {K U W:Type*} [Field K] [AddCommGroup U] [Module K U]
  [AddCommGroup W] [Module K W]

def Line (z:W) := Submodule.span K {z}

/-- Native rank≤1 maps have a genuine tensor representation. -/
theorem exists_tensor [FiniteDimensional K W] (T:Module.End K W)
    (h:Module.finrank K (LinearMap.range T)≤1) :
    ∃φ:W →ₗ[K] K,∃z:W,T=rankOne φ z := by
  classical
  by_cases hT:T=0
  · exact ⟨0,0,by rw [hT]; ext y; simp [rankOne]⟩
  have hn:∃x:W,T x≠0 := by
    by_contra hn
    push_neg at hn
    exact hT (by ext x; exact hn x)
  obtain ⟨x,hx⟩:=hn
  let M:=LinearMap.range T
  let z:M:=⟨T x,⟨x,rfl⟩⟩
  have hz:z≠0 := by intro hh; exact hx (congrArg Subtype.val hh)
  have hd:Module.finrank K M=1 := by
    have hp:0<Module.finrank K M := Nat.pos_of_ne_zero (fun hzero=>by
      letI : Subsingleton M := Module.finrank_zero_iff.mp hzero
      exact hz (Subsingleton.elim z 0))
    change Module.finrank K M≤1 at h
    omega
  let e:(M ≃ₗ[K] K):=(Module.nonempty_linearEquiv_of_finrank_eq_one hd).some.symm
  let φ:=e.toLinearMap.comp T.rangeRestrict
  let w:W:=(e.symm 1).1
  refine ⟨φ,w,?_⟩
  ext y
  have hh : e.symm (e (T.rangeRestrict y))=(e (T.rangeRestrict y)) • e.symm 1 := by
    rw [←map_smul]
    simp
  simpa [φ,w,rankOne] using congrArg Subtype.val hh

theorem scalar_cancel_line {z y:W} {c:K} (hc:c≠0) (h:c • z∈Line (K:=K) y) : z∈Line (K:=K) y := by
  have hh:=(Line (K:=K) y).smul_mem c⁻¹ h
  simpa [smul_smul,hc] using hh

theorem reverse_line {z y:W} (hz:z≠0) (hy:y≠0) (h:z∈Line (K:=K) y) : y∈Line (K:=K) z := by
  obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp h
  have hn:c≠0 := by intro hh; simp [hh] at hc; exact hz hc.symm
  apply scalar_cancel_line hn
  rw [hc]
  exact Submodule.mem_span_singleton_self _

theorem exists_nonzero_apply (φ:W →ₗ[K] K) (h:φ≠0) : ∃x,φ x≠0 := by
  by_contra h'
  push_neg at h'
  exact h (by ext x; exact h' x)

/-- If the sum of two tensors is rank one and their image generators
are independent, the second functional kills the first kernel. -/
theorem pair_kernel (φ ψ:W →ₗ[K] K) (z y:W)
    (hφ:φ≠0) (hy:y≠0) (hz:z∉Line (K:=K) y)
    (hs:∃χ:W →ₗ[K] K,∃t:W,rankOne φ z+rankOne ψ y=rankOne χ t) :
    ∀v,φ v=0 → ψ v=0 := by
  obtain ⟨χ,t,hs⟩:=hs
  intro v hv
  by_contra hp
  have hh:ψ v • y=χ v • t := by
    have he:=congrArg (fun A:Module.End K W=>A v) hs
    simpa [rankOne,hv] using he
  have ht:t≠0 := by
    intro hzero
    rw [hzero,smul_zero] at hh
    exact hy ((smul_eq_zero.mp hh).resolve_left hp)
  have hχ:χ v≠0 := by
    intro hzero
    rw [hzero,zero_smul] at hh
    exact hy ((smul_eq_zero.mp hh).resolve_left hp)
  have hyt:y∈Line (K:=K) t := by
    apply scalar_cancel_line hp
    rw [hh]
    exact (Line (K:=K) t).smul_mem _ (Submodule.mem_span_singleton_self _)
  have hty:t∈Line (K:=K) y := reverse_line hy ht hyt
  obtain ⟨x,hx⟩:=exists_nonzero_apply φ hφ
  have hx' : φ x • z+ψ x • y=χ x • t := by
    have he:=congrArg (fun A:Module.End K W=>A x) hs
    simpa [rankOne] using he
  have hmem:φ x • z∈Line (K:=K) y := by
    have hh:φ x • z=χ x • t-ψ x • y := eq_sub_of_add_eq hx'
    rw [hh]
    exact (Line (K:=K) y).sub_mem ((Line (K:=K) y).smul_mem _ hty)
      ((Line (K:=K) y).smul_mem _ (Submodule.mem_span_singleton_self _))
  exact hz (scalar_cancel_line hx hmem)

/-- A nonzero functional's kernel containment implies the opposite
containment when the other functional is also nonzero. -/
theorem kernel_reverse (φ ψ:W →ₗ[K] K) (hφ:φ≠0) (hψ:ψ≠0)
    (h:∀v,φ v=0 → ψ v=0) : ∀v,ψ v=0 → φ v=0 := by
  obtain ⟨x,hx⟩:=exists_nonzero_apply φ hφ
  have hc:∀v,ψ v=(ψ x/φ x)*φ v := by
    intro v
    have h0:φ (v-(φ v/φ x) • x)=0 := by
      simp [map_sub,map_smul,smul_eq_mul]
      field_simp <;> ring
    have hh:=h _ h0
    simp [map_sub,map_smul,smul_eq_mul] at hh
    field_simp at hh ⊢
    linear_combination hh
  have hpx:ψ x≠0 := by
    intro hz
    exact hψ (by ext v; rw [hc,hz]; simp)
  intro v hv
  have hh:=hc v
  rw [hv] at hh
  exact (mul_eq_zero.mp hh.symm).resolve_left (div_ne_zero hpx hx)

/-- Linear tensor families are either supported on one image line or
kill the kernel of one nonzero functional. The proof explicitly tests
the sum of each pair; individual rank-one status alone is insufficient. -/
theorem common_image_or_kernel (A:U →ₗ[K] Module.End K W)
    (ht:∀u,∃φ:W →ₗ[K] K,∃z:W,A u=rankOne φ z)
    (hn:∃u,A u≠0) :
    (∃z:W,z≠0 ∧ ∀u w,A u w∈Line (K:=K) z) ∨
    (∃φ:W →ₗ[K] K,φ≠0 ∧ ∀u w,φ w=0 → A u w=0) := by
  obtain ⟨u₀,hu₀⟩:=hn
  obtain ⟨φ,z,h₀⟩:=ht u₀
  have hz:z≠0 := by intro hz; exact hu₀ (by rw [h₀,hz]; ext w; simp [rankOne])
  have hφ:φ≠0 := by intro hφ; exact hu₀ (by rw [h₀,hφ]; ext w; simp [rankOne])
  by_cases hImg:∀u w,A u w∈Line (K:=K) z
  · exact Or.inl ⟨z,hz,hImg⟩
  · right
    push_neg at hImg
    obtain ⟨u₁,w₁,h₁⟩:=hImg
    obtain ⟨ψ,y,hy⟩:=ht u₁
    have hyn:y∉Line (K:=K) z := by
      intro hm
      apply h₁
      rw [hy]
      exact (Line (K:=K) z).smul_mem _ hm
    have hy0:y≠0 := by intro h; apply hyn; rw [h]; exact Submodule.zero_mem _
    have hψ:ψ≠0 := by intro h; apply h₁; rw [hy,h]; simp [rankOne]
    have hzn:z∉Line (K:=K) y := by intro hm; exact hyn (reverse_line hz hy0 hm)
    have hpair:=ht (u₀+u₁)
    rw [map_add,h₀,hy] at hpair
    have hker:=pair_kernel φ ψ z y hφ hy0 hzn hpair
    have hrev:=kernel_reverse φ ψ hφ hψ hker
    refine ⟨φ,hφ,?_⟩
    intro u w hw
    obtain ⟨η,t,ht'⟩:=ht u
    by_cases ht0:t=0
    · simp [ht',ht0,rankOne]
    by_cases htLine:t∈Line (K:=K) z
    · have hyt:y∉Line (K:=K) t := by
        intro hh
        exact hyn (Submodule.mem_span_singleton_trans hh htLine)
      have hp:=ht (u₁+u)
      rw [map_add,hy,ht'] at hp
      have hkill:=pair_kernel ψ η y t hψ ht0 hyt hp w (hker w hw)
      simp [ht',rankOne,hkill]
    · have hzt:z∉Line (K:=K) t := by intro hh; exact htLine (reverse_line hz ht0 hh)
      have hp:=ht (u₀+u)
      rw [map_add,h₀,ht'] at hp
      have hkill:=pair_kernel φ η z t hφ ht0 hzt hp w hw
      simp [ht',rankOne,hkill]

#print axioms exists_tensor
#print axioms pair_kernel
#print axioms kernel_reverse
#print axioms common_image_or_kernel
end RankFiveRankOneFamily
