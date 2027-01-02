import RankFiveHalfRootCoordinates
import RankFiveDimThreeOriginal
import RankFiveHalfRootFieldLine
import RankFiveHalfRootCommon

/-! UNCOMPILED. Actual ambient-to-coordinate bridge for the original
half-root problem. The complement is native and the old split
multiplication is consumed. No nilpotent-pencil assumption is made
here: its equation is produced from the original fixed cubic. -/
namespace RankFiveHalfRoot
open RankFiveAmbientRank RankFiveDimThreeAmbient RankFiveGeneralBlock
open Submodule
variable {K V : Type*} [Field K] [CharZero K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]

theorem ambient_quotient_dim_two
    (ω : V→ₗ[K] K) (e : V) (he : ω e=1)
    (S T : Submodule K (LinearMap.ker ω)) (hc : IsCompl T S)
    (hdV : Module.finrank K V=7) (hdS : Module.finrank K S=4) :
    Module.finrank K T=2 := by
  have hs : Function.Surjective ω := by
    intro a
    exact ⟨a • e,by simp [map_smul,he,smul_eq_mul]⟩
  have hr : LinearMap.range ω=⊤ := LinearMap.range_eq_top.mpr hs
  have hn := ω.finrank_range_add_finrank_ker
  rw [hr,finrank_top,Module.finrank_self,hdV] at hn
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq T S
  rw [hc.codisjoint.eq_top,hc.disjoint.eq_bot,finrank_top,finrank_bot,add_zero,hdS] at hsum
  omega

set_option maxHeartbeats 800000 in
set_option maxRecDepth 1024 in
/-- The exact original-facing data are extracted internally from a native
complement. The two outputs are the actual pencil equation and the
compatibility of its common kernel with the original algebra. -/
theorem ambient_half_root_pencil_and_transport
    (m : Mul K V) (ω : V→ₗ[K] K) (E : V)
    (S T : Submodule K (LinearMap.ker ω)) (hc : IsCompl T S)
    (h : RankFiveDimThreeOriginal.Conditions m ω E S)
    (hdV : Module.finrank K V=7) (hdS : Module.finrank K S=4)
    (hfixed : DifferencesFive m ω (-(3/2):K) (3/4:K) (-(1/8):K)) :
    let L := split ω E h.weight_e T S hc
    let M := transport m L
    let d := RankFiveDimThreeStructural.data M
    (∀ a b : K,let H := halfZ d+a • halfP d+b • halfR d
      (2:K) • H^4+H*H*halfP d+(2*a) • (H*H*halfR d)+H*halfR d=0) ∧
    (∀ w:S, halfZ d w=0 → halfP d w=0 → halfR d w=0 →
      m E w.val.val=(1/2:K) • w.val.val ∧
      ∀ x∈LinearMap.ker ω,m x w.val.val=0) := by
  let L := split ω E h.weight_e T S hc
  let M := transport m L
  let d := RankFiveDimThreeStructural.data M
  have hL (x:Space K T S) : L x=x.1 • E+x.2.1.1.1+x.2.2.1.1 :=
    split_apply ω E h.weight_e T S hc x
  have he : L (RankFiveGeneralBlock.e:Space K T S)=E := by rw [hL]; simp [RankFiveGeneralBlock.e]
  have hw : ∀x,ω (L x)=RankFiveGeneralBlock.weight x := by
    intro x
    have h1:ω x.2.1.1.1=0:=x.2.1.1.2
    have h2:ω x.2.2.1.1=0:=x.2.2.1.2
    rw [hL]
    simp [map_add,map_smul,smul_eq_mul,h.weight_e,h1,h2,RankFiveGeneralBlock.weight]
  have hW (w:S) : L (RankFiveDimThreeStructural.wIn w)=w.val.val := by
    rw [hL]
    simp [RankFiveDimThreeStructural.wIn]
  have hm : RankFiveDimThreeStructural.Conditions M := by
    refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
    · intro x y
      apply L.injective
      rw [transport_apply,transport_apply,h.comm]
    · intro x y
      rw [←hw (M x y),transport_apply,h.baric,hw,hw]
    · intro w
      obtain ⟨v,hv⟩:=h.stable w
      refine ⟨v,L.injective ?_⟩
      rw [transport_apply,he,hW,hW,hv]
    · intro x y hx hy
      have hx':ω (L x)=0:=by rw [hw,hx]
      have hy':ω (L y)=0:=by rw [hw,hy]
      obtain ⟨v,hv⟩:=h.nsquare ⟨L x,hx'⟩ ⟨L y,hy'⟩
      refine ⟨v,L.injective ?_⟩
      rw [transport_apply,hW]
      exact hv
    · intro v w
      apply L.injective
      rw [transport_apply,hW,hW,map_zero,h.wsquare]
    · exact transport_generated m L E _ he h.gen
    · obtain ⟨r,hr,ht⟩:=h.rank
      refine ⟨r,hr,?_⟩
      exact transport_train m ω weight L hw r ht
  have hformula := RankFiveDimThreeStructural.actual_formula M hm
  have hD : DifferencesFive M weight (-(3/2):K) (3/4:K) (-(1/8):K) := by
    intro x hx
    apply L.injective
    have hx' : ω (L x)=1 := by rw [hw,hx]
    have hh := hfixed (L x) hx'
    have hPP (i : ℕ) : L (pp M x i) = pp m (L x) i := transport_pp m L x i
    simpa only [map_add,map_sub,map_smul,map_zero,hPP] using hh
  have hcr : HalfRootCubic d := fixed_cubic_from_differences M d hformula hD
  have hdimT := ambient_quotient_dim_two ω E h.weight_e S T hc hdV hdS
  obtain ⟨hJ2,hspan,hj⟩ := half_root_cyclic_two M d hformula hm.gen hdimT hcr
  change (∀ a b : K, let H := halfZ d+a • halfP d+b • halfR d;
    (2:K) • H^4+H*H*halfP d+(2*a) • (H*H*halfR d)+H*halfR d=0) ∧ _
  refine ⟨full_pencil_from_half_relation d hcr hJ2,?_⟩
  intro w hz hp hr
  obtain ⟨heig,hann⟩ := actual_kernel_from_three_maps M d hformula hspan w hz hp hr
  constructor
  · have hh := congrArg L heig
    rw [transport_apply,he,hW,map_smul,hW] at hh
    exact hh
  · intro x hx
    obtain ⟨y,rfl⟩ := L.surjective x
    have hy : y∈LinearMap.ker weight := by
      change weight y=0
      rw [←hw]
      exact hx
    have hh := congrArg L (hann y hy)
    rw [transport_apply,hW,map_zero] at hh
    exact hh

-- #print axioms ambient_quotient_dim_two
-- #print axioms ambient_half_root_pencil_and_transport
end RankFiveHalfRoot
