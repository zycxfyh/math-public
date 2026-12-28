/- Exact original F2 split square-zero radical-dimension-three result:
   only the original R-module, finite generation, faithfulness and IMM
   hypotheses. The k-structure and finite dimension are derived internally.
   No unproved theorem of the source paper is an axiom. -/
import SplitThreeFinalCatalog
import Mathlib.RingTheory.Finiteness.Cardinality
set_option autoImplicit false
namespace P029.OriginalFinal
open P029.SplitRing P029.FinalCatalog P029.ActualIMM

theorem finite_models (i:Index):Module.Finite (R K) (Model i):=by
  have hh:0<Nat.card (Model i):=by
    rw [model_size_card]
    rcases i with a|(b|(c|d)) <;> norm_num [sizeTag]
  letI : Finite (Model i):=(Nat.card_pos_iff.mp hh).2
  exact Module.Finite.of_finite

theorem original_finitely_generated_catalog
    (M:Type*)[AddCommGroup M][Module (R K) M][Module.Finite (R K) M]
    [FaithfulSMul (R K) M](h:IsIMM (R K) M):
    ∃! i:Index,Nonempty (Model i≃ₗ[R K] M):=by
  letI : Finite (R K) := (Nat.card_pos_iff.mp (by rw [card_regular]; decide)).2
  letI : Finite M:=Module.finite_of_finite (R K)
  letI : Module K M:=Module.compHom M (algebraMap K (R K))
  letI : IsScalarTower K (R K) M:=⟨by
    intro a r m
    change (a • r) • m=(algebraMap K (R K) a) • (r • m)
    calc
      (a • r) • m = ((algebraMap K (R K) a)*r) • m := congrArg (fun s:R K=>s • m) (Algebra.smul_def a r)
      _ = _ := mul_smul _ _ _⟩
  letI : Module.Finite K M:=Module.Finite.of_finite
  exact original_exhaustive_catalog h

/-- A finite family of 107 pairwise nonisomorphic, genuine faithful
    finitely generated IMM representatives, exhausting every original
    finitely generated faithful module over this fixed ring. -/
theorem fixed_binary_split_classification :
    Nat.card Index=107 ∧
    (∀ i:Index,Module.Finite (R K) (Model i) ∧ FaithfulSMul (R K) (Model i) ∧ IsIMM (R K) (Model i)) ∧
    (∀ i j:Index,Nonempty (Model i≃ₗ[R K] Model j)→i=j) :=
  ⟨index_card,fun i=>⟨finite_models i,every_model_accepted i⟩,model_unique⟩

#print axioms fixed_binary_split_classification
#print axioms original_finitely_generated_catalog
end P029.OriginalFinal
