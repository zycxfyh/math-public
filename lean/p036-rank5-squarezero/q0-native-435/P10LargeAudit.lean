import P10LargeOriginal
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.FinCases

noncomputable section
namespace P10LargeField
open Q0Native P10NativeGuardOriginal
open Polynomial
variable {K V:Type*}[Field K][AddCommGroup V][Module K V]

theorem five_iff_fintype_card [Fintype K]:FivePoints K↔5≤Fintype.card K:=by
  constructor
  · rintro ⟨f,hf⟩
    simpa using Fintype.card_le_of_injective f hf
  · intro h
    let e:=Fintype.equivFin K
    refine ⟨fun i=>e.symm ⟨i.val,lt_of_lt_of_le i.isLt h⟩,?_⟩
    intro a b hab
    apply Fin.ext
    exact congrArg (fun z:Fin (Fintype.card K)=>z.val) (e.symm.injective hab)

theorem five_of_infinite [Infinite K]:FivePoints K:=by
  refine ⟨fun i=>(Infinite.natEmbedding K) i.val,?_⟩
  intro a b hab
  exact Fin.ext ((Infinite.natEmbedding K).injective hab)

theorem original_char3_five (m:Mul K V)(ω:V→ₗ[K]K)(E N:V)(S:Submodule K V)
    (h:Conditions m ω E N S)(h3:(3:K)=0)(hFive:FivePoints K)
    (hIdem:∃p:V,ω p=1∧m p p=p):
    PlenaryAt m ω 10:=by
  have hTwo:(2:K)≠0:=by
    intro h2
    have h31:(3:K)=1:=by linear_combination h2
    rw [h31] at h3
    exact one_ne_zero h3
  exact original_plenary_rank_at_most_ten_five m ω E N S h hTwo hFive hIdem

local instance : Fact (Nat.Prime 3):=⟨by decide⟩
local instance : Fact (Nat.Prime 5):=⟨by decide⟩

theorem F5_five:FivePoints (ZMod 5):=by
  apply (five_iff_fintype_card (K:=ZMod 5)).mpr
  simp [ZMod.card]
theorem F3_no_five:¬FivePoints (ZMod 3):=by
  intro h
  have hh:5≤Fintype.card (ZMod 3):=(five_iff_fintype_card (K:=ZMod 3)).mp h
  rw [ZMod.card] at hh
  omega

theorem F3_cubic_vanishes(u:ZMod 3):u^3-u=0:=by
  fin_cases u
  · change (0:ZMod 3)^3-0=0;decide
  · change (1:ZMod 3)^3-1=0;decide
  · change (2:ZMod 3)^3-2=0;decide

theorem F3_cubic_coeff_nonzero:((X^3-X:(ZMod 3)[X]).coeff 3)≠0:=by
  simp [coeff_sub,coeff_X_pow,coeff_X]

#check P10NativeGuardOriginal.original_plenary_rank_at_most_ten_five
#check P10NativeGuardOriginal.original_nonzero_plenary_annihilator_ten_five
#check P10NativeGuardOriginal.original_generator_guards_five
#check FivePoints
#print axioms P10NativeGuardOriginal.original_plenary_rank_at_most_ten_five
#print axioms P10NativeGuardOriginal.original_nonzero_plenary_annihilator_ten_five
#print axioms P10NativeGuardOriginal.original_generator_guards_five
#print axioms P10NativeGuardFormalValues.actual_formal_F1_five
#print axioms P10NativeGuardFormalValues.actual_formal_F2_five
#print axioms P10NativeGuardPencilTransport.actual_formal_P2_five
#print axioms P10NativeGuardRepeatedResult.repeated_guards_five
#print axioms P10NativeGuardDistinctResult.distinct_guards_five
#print axioms RankFiveQ1IdempotentTenAnnihilator.feature_ann10_five
#print axioms original_char3_five
#print axioms five_iff_fintype_card
#print axioms five_of_infinite
#print axioms F5_five
#print axioms F3_no_five
#print axioms F3_cubic_vanishes
#print axioms F3_cubic_coeff_nonzero
end P10LargeField
