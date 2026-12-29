import RankFiveQ1SharpFourDegree
import RankFiveSharpFourOriginalLower

noncomputable section
namespace RankFiveQ1SharpFourWitnessBridge
open RankFiveSharpFourWitness RankFiveAmbientRank RankFiveOriginal RankFiveSplitTransport
open RankFiveSharpFourOriginalLower RankFiveQ1SharpFourDegree
open scoped BigOperators

def secondAmbient:V→ₗ[ℚ]ℚ where
  toFun x:=x 1
  map_add' _ _:=rfl
  map_smul' _ _:=rfl
def Sflat:Submodule ℚ V:=LinearMap.ker wt ⊓ LinearMap.ker secondAmbient

theorem mem_flat(x:V):x∈Sflat↔x 0=0 ∧ x 1=0:=Iff.rfl

/-- Identify the previously verified rational W6 literal witness with
the EXACT original geometric codimension-one Conditions consumed by
the new arbitrary-field upper theorem. -/
theorem witness_conditions:RankFiveOriginal.Conditions m wt (b 0) (b 1) Sflat:=by
  have old:=witness_structure
  refine ⟨?_,old.comm,old.baric,?_,?_,?_,?_,old.rank⟩
  · refine ⟨?_,?_,?_,?_,?_⟩
    · norm_num [wt,b]
    · norm_num [wt,b]
    · exact inf_le_left
    · intro h
      have hh:=(mem_flat (b 1)).mp h
      norm_num [b] at hh
    · apply le_antisymm
      · apply sup_le
        · apply Submodule.span_le.mpr; intro x hx
          rw [Set.mem_singleton_iff] at hx
          subst x
          change wt (b 1)=0
          norm_num [wt,b]
        · exact inf_le_left
      · intro x hx
        have hx0:x 0=0:=hx
        let w:=x-x 1 • b 1
        have hw:w∈Sflat:=(mem_flat w).mpr (by
          constructor <;> simp [w,b,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,hx0])
        exact Submodule.mem_sup.mpr ⟨x 1 • b 1,Submodule.mem_span_singleton.mpr ⟨x 1,rfl⟩,w,hw,by dsimp [w]; abel⟩
  · intro x hx
    obtain ⟨h0,h1⟩:=(mem_flat x).mp hx
    exact (mem_flat _).mpr (by constructor <;> simp [m_apply,prod,b,h0,h1])
  · intro x hx y hy
    have h0:x 0=0:=hx
    have h1:y 0=0:=hy
    exact (mem_flat _).mpr (by constructor <;> simp [m_apply,prod,h0,h1])
  · intro x hx y hy
    obtain ⟨hx0,hx1⟩:=(mem_flat x).mp hx
    obtain ⟨hy0,hy1⟩:=(mem_flat y).mp hy
    funext i; fin_cases i <;> simp [m_apply,prod,hx0,hx1,hy0,hy1]
  · exact generation

#check ambient_degree_four_any_field m wt (b 0) (b 1) Sflat witness_conditions (by norm_num) (by norm_num)
#print axioms witness_conditions
#print axioms RankFiveSharpFourOriginalLower.no_cubic_literal
#print axioms RankFiveSharpFourWitness.exact_rank_five
#print axioms RankFiveSharpFourWitness.square_chain
end RankFiveQ1SharpFourWitnessBridge
