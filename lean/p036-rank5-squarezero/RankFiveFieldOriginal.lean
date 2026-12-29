import RankFiveFieldStructural
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

namespace RankFiveFieldOriginal
open RankFiveAmbientRank RankFiveFieldEmbedding RankFiveFieldStructural
variable {K V:Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Original rank-five structural theorem over every field of
characteristic different from two and three. The scalar extension is
explicit, injective, semilinear and spanning; both rank identity and
all ideal/monogenic constraints survive. Finite fields are included,
using homogeneous polynomial degree five <= cardinal of K. -/
theorem original_dim_three_after_algebraicClosure
    [FiniteDimensional K V] (m:Mul K V) (ω:V→ₗ[K] K) (E:V)
    (S:Submodule K (LinearMap.ker ω))
    (h:RankFiveDimThreeOriginal.Conditions m ω E S)
    (hd:Module.finrank K S≤3) (hTwo:(2:K)≠0) (hThree:(3:K)≠0) :
    let L:=AlgebraicClosure K
    let X:=Fin (Module.finrank K V)→L
    ∃ M:Mul L X,∃η:X→ₗ[L] L,∃j:V→ₛₗ[algebraMap K L]X,
      Function.Injective j ∧ Submodule.span L (Set.range j)=⊤ ∧
      Module.finrank L X=Module.finrank K V ∧
      (∀x y,j (m x y)=M (j x) (j y)) ∧
      (∀x,η (j x)=algebraMap K L (ω x)) ∧
      (∃S':Submodule L (LinearMap.ker η),Module.finrank L S'≤Module.finrank K S ∧
        RankFiveDimThreeOriginal.Conditions M η (j E) S') ∧
      RankFiveCanonical.CanonicalBasis M η (j E) := by
  let L:=AlgebraicClosure K
  let φ:=algebraMap K L
  let b:=Module.finBasis K V
  let X:=Fin (Module.finrank K V)→L
  let M:Mul L X:=extendedMul φ b m
  let η:X→ₗ[L] L:=extendedWeight φ b ω
  let j:V→ₛₗ[φ]X:=embed φ b
  let S':Submodule L (LinearMap.ker η):=extendedW ω S η φ j
  have hi:Function.Injective j:=embed_injective φ b
  have hs:Submodule.span L (Set.range j)=⊤:=embed_spans φ b
  have hm:∀x y,j (m x y)=M (j x) (j y):=embed_product φ b m
  have hw:∀x,η (j x)=φ (ω x):=embed_weight φ b ω
  have hr:RankAtMostFive M η:=extended_rank φ b m ω hTwo hThree h.rank
  have hC:RankFiveDimThreeOriginal.Conditions M η (j E) S':=
    structural_extension m ω E S h M η φ j hs hm hw hr
  have hdim:Module.finrank L S'≤Module.finrank K S:=
    extendedW_dim ω S η φ j hw
  have hdim':Module.finrank L S'≤3:=hdim.trans hd
  have h2:(2:L)≠0 := by
    intro hh; apply hTwo; apply φ.injective
    calc
      φ (2:K) = (2:L) := by exact map_ofNat φ 2
      _ = 0 := hh
      _ = φ 0 := (map_zero φ).symm
  have h3:(3:L)≠0 := by
    intro hh; apply hThree; apply φ.injective
    calc
      φ (3:K) = (3:L) := by exact map_ofNat φ 3
      _ = 0 := hh
      _ = φ 0 := (map_zero φ).symm
  have hcanonical:=RankFiveDimThreeOriginal.original_genetic_closed M η (j E) S' hC hdim' h2 h3
  refine ⟨M,η,j,hi,hs,?_,hm,hw,⟨S',hdim,hC⟩,hcanonical⟩
  simp [X,Module.finrank_fintype_fun_eq_card]

#print axioms original_dim_three_after_algebraicClosure
end RankFiveFieldOriginal
