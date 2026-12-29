import RankFiveFamilyFlag
import RankFiveRegular3
import RankFiveGeneralNil

namespace RankFiveDimThreeFlag
open RankFiveFamilyFlag RankFiveRegular3 RankFiveJordanChain
open RankFiveRankOneFamily RankFiveRankOneCore RankFiveSuttlesBridge
open RankFiveInvariantTransfer RankFiveFullFlag
open RankFiveGeneralBlock RankFiveGeneralNil RankFiveAmbientRank
variable {K U W:Type*} [Field K] [AddCommGroup U] [Module K U]
  [AddCommGroup W] [Module K W]

theorem nil_dim2_square [FiniteDimensional K W] (A:Module.End K W)
    (h:A^4=0) (hd:Module.finrank K W≤2) : A^2=0 := by
  by_contra hn
  have h3:=nil_four_to_three A h (by omega)
  obtain ⟨b,_⟩:=rank_two_basis A h3 hn (by omega)
  have hh:=Module.finrank_eq_card_basis b
  simp at hh
  omega

theorem dim_three_flag [IsAlgClosed K] [FiniteDimensional K W]
    (E:Module.End K U) (a:U) (B:Module.End K W) (A:U →ₗ[K] Module.End K W)
    (q2 q1 q0:K) (hTwo:(2:K)≠0) (hThree:(3:K)≠0)
    (hd:Module.finrank K W≤3) (hn:∀u,A u^4=0)
    (hcycle:Submodule.span K {a,E a,E (E a)}=⊤)
    (hδ:∀u,deltaOp E a B A q2 q1 q0 u=0) :
    HasFamilyFlag A B := by
  by_cases hs:∀u,A u^2=0
  · exact rank_one_family_flag E a B A q2 q1 q0 hTwo hn hδ
      (fun u=>exists_tensor (A u) (nil_square_rank_le_one (A u) (hs u) hd))
  · push_neg at hs
    obtain ⟨u0,hu0⟩:=hs
    have h3:∀u,A u^3=0:=fun u=>nil_four_to_three (A u) (hn u) hd
    obtain ⟨w,hw,ha,lam,hb⟩:=regular_eigenline E a B A q2 q1 q0 hTwo hThree hd h3 hcycle hδ u0 hu0
    let S:=Submodule.span K {w}
    let hA:=fun u=>(span_eigenline_stable (A u) B w lam (ha u) hb).1
    have hB:∀x∈S,B x∈S := by
      intro x hx
      obtain ⟨c,rfl⟩:=Submodule.mem_span_singleton.mp hx
      rw [map_smul,hb,smul_smul]
      exact Submodule.mem_span_singleton.mpr ⟨c*lam,rfl⟩
    have hS:Module.finrank K S=1 := finrank_span_singleton hw
    have hqdim:Module.finrank K (W ⧸ S)≤2 := by
      have hh:=S.finrank_quotient_add_finrank
      omega
    let Aq:=qFamily A S hA
    let Bq:=qEnd B S hB
    have hqNil:=qFamily_nil A S hA hn
    have hqδ:=qFamily_delta E a A B S hA hB q2 q1 q0 hδ
    have ht:∀u,∃φ:(W ⧸ S)→ₗ[K] K,∃z:W ⧸ S,Aq u=rankOne φ z := by
      intro u
      apply exists_tensor
      exact nil_square_rank_le_one (Aq u)
        (nil_dim2_square (Aq u) (hqNil u) hqdim) (le_trans hqdim (by decide))
    have hf:=rank_one_family_flag E a Bq Aq q2 q1 q0 hTwo hqNil hqδ ht
    exact lift_family_flag A B w hw lam ha hb hf

/-- Native actual rank-five coordinate algebra, monogenicity and
dimension at most three of square-zero W imply a full invariant flag
on W. The original algebra structure is used to derive every identity. -/
theorem ambient_W_flag [IsAlgClosed K] [FiniteDimensional K W]
    (m:Mul K (Space K U W)) (d:Data K U W)
    (h:∀x y,m x y=formula d x y) (hg:RankFiveCyclicPencil.Generated m)
    (hr:RankAtMostFive m weight) (hd:Module.finrank K W≤3)
    (hTwo:(2:K)≠0) (hThree:(3:K)≠0) :
    HasFamilyFlag d.A d.B := by
  obtain ⟨q2,q1,q0,hc⟩:=train_cubic_relation m d h hr
  exact dim_three_flag d.E d.a d.B d.A q2 q1 q0 hTwo hThree hd
    (four_zero m d h hr hTwo) (RankFiveCyclicPencil.cyclic_three m d h hg q2 q1 q0 hc)
    (delta_zero d q2 q1 q0 hc)

#print axioms nil_dim2_square
#print axioms dim_three_flag
#print axioms ambient_W_flag
end RankFiveDimThreeFlag
