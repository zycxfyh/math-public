import RankFiveHalfRootAmbient
import RankFiveHalfRootNilpotent

/-! UNCOMPILED complete original-facing candidate for the characteristic-zero
half-root cubic, dimension seven, stable square-zero four-space subcase
of Piontkovski–Zitan Question 5.13. No supplied coordinate/model/pencil,
matrix nilpotence, common annihilator, quotient or canonical-basis premise.
The actual Conditions and fixed train polynomial are the original scope. -/
namespace RankFiveHalfRoot
open RankFiveAmbientRank RankFiveDimThreeAmbient RankFiveGeneralBlock
open RankFiveDimThreeOriginal
variable {K V : Type*} [Field K] [CharZero K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]

set_option maxRecDepth 1024 in
set_option maxHeartbeats 800000 in
theorem original_half_root_cubic_seven
    (m : Mul K V) (ω : V→ₗ[K] K) (E : V)
    (S : Submodule K (LinearMap.ker ω))
    (h : Conditions m ω E S)
    (hdV : Module.finrank K V=7) (hdS : Module.finrank K S=4)
    (hfixed : DifferencesFive m ω (-(3/2):K) (3/4:K) (-(1/8):K)) :
    let L:=AlgebraicClosure K
    let X:=Fin (Module.finrank K V)→L
    ∃ M:Mul L X,∃η:X→ₗ[L] L,∃j:V→ₛₗ[algebraMap K L]X,
      Function.Injective j ∧ Submodule.span L (Set.range j)=⊤ ∧
      Module.finrank L X=Module.finrank K V ∧
      (∀x y,j (m x y)=M (j x) (j y)) ∧
      (∀x,η (j x)=algebraMap K L (ω x)) ∧
      (∃S':Submodule L (LinearMap.ker η),Module.finrank L S'≤Module.finrank K S ∧
        Conditions M η (j E) S') ∧ RankFiveCanonical.CanonicalBasis M η (j E) := by
  obtain ⟨T,hcomp⟩ := S.exists_isCompl
  let L:=split ω E h.weight_e T S hcomp.symm
  let M:=transport m L
  let d:=RankFiveDimThreeStructural.data M
  obtain ⟨hpencil,hline⟩ :=
    ambient_half_root_pencil_and_transport m ω E S T hcomp.symm h hdV hdS hfixed
  change (∀ a b : K, let H := halfZ d+a • halfP d+b • halfR d;
    (2:K) • H^4+H*H*halfP d+(2*a) • (H*H*halfR d)+H*halfR d=0) at hpencil
  change (∀ w:S, halfZ d w=0 → halfP d w=0 → halfR d w=0 →
    m E w.val.val=(1/2:K) • w.val.val ∧ ∀ x∈LinearMap.ker ω,m x w.val.val=0) at hline
  have hnil := half_root_full_pencil_nilpotent (halfZ d) (halfP d) (halfR d) hdS hpencil
  obtain ⟨w,hw,hzw,hpw,hrw⟩ :=
    common_kernel_of_nilpotent_full_pencil (halfZ d) (halfP d) (halfR d) hdS hnil hpencil
  obtain ⟨he,hn⟩ := hline w hzw hpw hrw
  exact original_genetic_of_line_after_algebraicClosure m ω E S h (by omega)
    w hw (1/2:K) he hn

-- #print axioms original_half_root_cubic_seven
end RankFiveHalfRoot
