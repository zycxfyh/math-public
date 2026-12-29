import RankFiveJordanChain
import Mathlib.LinearAlgebra.Quotient.Basic

noncomputable section
namespace RankFiveQ1MinProbe
open scoped BigOperators
variable {K W U:Type*} [Field K] [AddCommGroup W] [Module K W] [AddCommGroup U] [Module K U]

/-- Triangular probes, with arbitrary common linear codomain, give a
dimension lower bound. No numerical rank certificate. -/
theorem triangular {n:ℕ} (v:Fin n→W) (L:Fin n→W→ₗ[K]U)
    (diag:∀i,L i (v i)≠0)
    (upper:∀i j,i<j→L i (v j)=0):LinearIndependent K v:=by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro g hg
  have hz(m:ℕ)(hm:m<n):g ⟨m,hm⟩=0:=by
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      let i:Fin n:=⟨m,hm⟩
      have hh:=congrArg (L i) hg
      simp only [map_sum,map_smul,map_zero] at hh
      have hs:(∑j:Fin n,g j • L i (v j))=g i • L i (v i):=by
        apply Finset.sum_eq_single i
        · intro j hj hji
          by_cases hj' : j < i
          · have hgj:g j=0:=ih j.val hj' j.isLt
            rw [hgj,zero_smul]
          · have hij : i < j:=lt_of_le_of_ne (le_of_not_gt hj') (Ne.symm hji)
            rw [upper i j hij,smul_zero]
        · simp
      rw [hs] at hh
      exact (smul_eq_zero.mp hh).resolve_right (diag i)
  intro i
  exact hz i.val i.isLt

theorem dimension [FiniteDimensional K W] {n:ℕ}(v:Fin n→W)(L:Fin n→W→ₗ[K] U)
    (diag:∀i,L i (v i)≠0)(upper:∀i j,i<j→L i (v j)=0):n≤Module.finrank K W:=by
  simpa using (triangular v L diag upper).fintype_card_le_finrank

/-- Quotient by an actual one-dimensional terminal image. -/
theorem quotient_nonzero (N:Module.End K W)(z h:W)(hz:z≠0)(hN:N z=h)(hh:N h=0):
    (Submodule.span K {h}).mkQ z≠0:=by
  intro hq
  have hm:z∈LinearMap.ker ((Submodule.span K {h}).mkQ):=hq
  rw [Submodule.ker_mkQ] at hm
  obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp hm
  have h0:h=0:=by
    rw [←hN,←hc,map_smul,hh,smul_zero]
  apply hz
  rw [←hc,h0,smul_zero]

#print axioms triangular
#print axioms dimension
#print axioms quotient_nonzero
end RankFiveQ1MinProbe