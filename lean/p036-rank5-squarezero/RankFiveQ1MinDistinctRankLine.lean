import RankFiveJordanChain
import RankFiveQ1MinDistinctFrame

noncomputable section
namespace RankFiveQ1MinDistinctRankLine
open RankFiveJordanChain
variable {K W:Type*}[Field K][AddCommGroup W][Module K W]
local notation "E" => Module.End K W

theorem span_of_rank_le_one [FiniteDimensional K W](S:Submodule K W)
    (h:Module.finrank K S≤1)(z:W)(hz:z≠0)(hm:z∈S):
    S=Submodule.span K {z}:=by
  apply Eq.symm
  apply Submodule.eq_of_le_of_finrank_le
  · apply Submodule.span_le.mpr
    intro x hx
    have he:x=z:=Set.mem_singleton_iff.mp hx
    rwa [he]
  · rw [finrank_span_singleton hz]
    exact h

theorem square_image_line [FiniteDimensional K W](A:E)(ha:A*A=0)(hd:Module.finrank K W≤3)
    (z:W)(hz:z≠0)(hm:z∈LinearMap.range A):
    LinearMap.range A=Submodule.span K {z}:=
  span_of_rank_le_one _ (nil_square_rank_le_one A (by simpa [pow_two] using ha) hd) z hz hm

theorem kernel_line_of_nonzero [FiniteDimensional K W](Y:E)
    (hd:Module.finrank K W≤2)(hn:Y≠0)(z:W)(hz:z≠0)(hYz:Y z=0):
    LinearMap.ker Y=Submodule.span K {z}:=by
  have hR:LinearMap.range Y≠⊥:=by
    intro h
    apply hn
    ext x
    have hh:Y x∈LinearMap.range Y:=⟨x,rfl⟩
    rw [h,Submodule.mem_bot] at hh
    exact hh
  have hpos:0<Module.finrank K (LinearMap.range Y):=
    Nat.pos_of_ne_zero (fun e=>hR (Submodule.finrank_eq_zero.mp e))
  have h:=Y.finrank_range_add_finrank_ker
  have hk:Module.finrank K (LinearMap.ker Y)≤1:=by omega
  exact span_of_rank_le_one _ hk z hz hYz

/-- A native basis coordinate supplies a linear coefficient map for a
fixed nonzero vector. Used only when the image has been proved a line. -/
theorem line_coordinate [FiniteDimensional K W](t:W)(ht:t≠0):
    ∃g:W→ₗ[K]K,g t=1∧∀x∈Submodule.span K {t},x=g x • t:=by
  let b:=Module.finBasis K W
  have ex:∃i,b.repr t i≠0:=by
    by_contra hn
    push_neg at hn
    apply ht
    apply b.repr.injective
    ext i
    simpa using hn i
  obtain ⟨i,hi⟩:=ex
  let g:W→ₗ[K]K:=(b.repr t i)⁻¹ • b.coord i
  have hg:g t=1:=by simp [g,Module.Basis.coord_apply,smul_eq_mul,inv_mul_cancel₀ hi]
  refine ⟨g,hg,?_⟩
  intro x hx
  obtain ⟨c,rfl⟩:=Submodule.mem_span_singleton.mp hx
  rw [map_smul,hg,smul_eq_mul,mul_one]

#print axioms span_of_rank_le_one
#print axioms square_image_line
#print axioms kernel_line_of_nonzero
#print axioms line_coordinate
end RankFiveQ1MinDistinctRankLine