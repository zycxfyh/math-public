import P036F3SplitUpper12Relations
import P036F3SplitUpper12CertAssembly
/- Static evaluator bridge: actual operator equalities imply all literal
   rows evaluate to zero. The single exact positive-sign certificate is
   the existing sparse native checker, with x used in both unused tags. -/
noncomputable section
namespace P036F3SplitUpper12
open Module P036F3PointwiseCert P036F3EpsilonCert RankFiveQ1DoubleWord
open P036F3SplitUpper12Cert
variable {W:Type*}[AddCommGroup W][Module F W]
local notation "Ew"=>Module.End F W
theorem rows_evaluate_zero (T A:Ew)(h:AltRel T A)(i:Nat)(x:W):
    evalOp A T x (opTerms i)=0:=by
  have htwo:(2:F)=-1:=by decide
  rcases i with _|i
  · have hh:=LinearMap.congr_fun h.a4 x
    simp [opTerms,evalOp,word,letter,m0,mp,mm,cp,cm,zz,ll,ss,pow_succ',
      Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.sub_apply,
      LinearMap.zero_apply,map_add,map_sub,map_neg,map_smul,htwo,neg_one_smul] at hh ⊢ <;>
      linear_combination (norm:=skip) hh <;> rw [← zero_smul F x] <;> match_scalars <;> decide
  rcases i with _|i
  · have hh:=LinearMap.congr_fun h.z0 x
    simp [opTerms,evalOp,word,letter,m0,mp,mm,cp,cm,zz,ll,ss,pow_succ',
      Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.sub_apply,
      LinearMap.zero_apply,map_add,map_sub,map_neg,map_smul,htwo,neg_one_smul] at hh ⊢ <;>
      linear_combination (norm:=skip) hh <;> rw [← zero_smul F x] <;> match_scalars <;> decide
  rcases i with _|i
  · have hh:=LinearMap.congr_fun h.r2 x
    simp [opTerms,evalOp,word,letter,m0,mp,mm,cp,cm,zz,ll,ss,pow_succ',
      Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.sub_apply,
      LinearMap.zero_apply,map_add,map_sub,map_neg,map_smul,htwo,neg_one_smul] at hh ⊢ <;>
      linear_combination (norm:=skip) hh <;> rw [← zero_smul F x] <;> match_scalars <;> decide
  rcases i with _|i
  · have hh:=LinearMap.congr_fun h.r3 x
    simp [opTerms,evalOp,word,letter,m0,mp,mm,cp,cm,zz,ll,ss,pow_succ',
      Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.sub_apply,
      LinearMap.zero_apply,map_add,map_sub,map_neg,map_smul,htwo,neg_one_smul] at hh ⊢ <;>
      linear_combination (norm:=skip) hh <;> rw [← zero_smul F x] <;> match_scalars <;> decide
  rcases i with _|i
  · have hh:=LinearMap.congr_fun h.lz x
    simp [opTerms,evalOp,word,letter,m0,mp,mm,cp,cm,zz,ll,ss,pow_succ',
      Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.sub_apply,
      LinearMap.zero_apply,map_add,map_sub,map_neg,map_smul,htwo,neg_one_smul] at hh ⊢ <;>
      linear_combination (norm:=skip) hh <;> rw [← zero_smul F x] <;> match_scalars <;> decide
  rcases i with _|i
  · have hh:=LinearMap.congr_fun h.sz x
    simp [opTerms,evalOp,word,letter,m0,mp,mm,cp,cm,zz,ll,ss,pow_succ',
      Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.sub_apply,
      LinearMap.zero_apply,map_add,map_sub,map_neg,map_smul,htwo,neg_one_smul] at hh ⊢ <;>
      linear_combination (norm:=skip) hh <;> rw [← zero_smul F x] <;> match_scalars <;> decide
  rcases i with _|i
  · have hh:=LinearMap.congr_fun h.lcp x
    simp [opTerms,evalOp,word,letter,m0,mp,mm,cp,cm,zz,ll,ss,pow_succ',
      Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.sub_apply,
      LinearMap.zero_apply,map_add,map_sub,map_neg,map_smul,htwo,neg_one_smul] at hh ⊢ <;>
      linear_combination (norm:=skip) hh <;> rw [← zero_smul F x] <;> match_scalars <;> decide
  rcases i with _|i
  · have hh:=LinearMap.congr_fun h.scp x
    simp [opTerms,evalOp,word,letter,m0,mp,mm,cp,cm,zz,ll,ss,pow_succ',
      Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.sub_apply,
      LinearMap.zero_apply,map_add,map_sub,map_neg,map_smul,htwo,neg_one_smul] at hh ⊢ <;>
      linear_combination (norm:=skip) hh <;> rw [← zero_smul F x] <;> match_scalars <;> decide
  rcases i with _|i
  · have hh:=LinearMap.congr_fun h.lcm x
    simp [opTerms,evalOp,word,letter,m0,mp,mm,cp,cm,zz,ll,ss,pow_succ',
      Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.sub_apply,
      LinearMap.zero_apply,map_add,map_sub,map_neg,map_smul,htwo,neg_one_smul] at hh ⊢ <;>
      linear_combination (norm:=skip) hh <;> rw [← zero_smul F x] <;> match_scalars <;> decide
  rcases i with _|i
  · have hh:=LinearMap.congr_fun h.scm x
    simp [opTerms,evalOp,word,letter,m0,mp,mm,cp,cm,zz,ll,ss,pow_succ',
      Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.sub_apply,
      LinearMap.zero_apply,map_add,map_sub,map_neg,map_smul,htwo,neg_one_smul] at hh ⊢ <;>
      linear_combination (norm:=skip) hh <;> rw [← zero_smul F x] <;> match_scalars <;> decide
  · rfl

theorem A3_cp2_zero (T A:Ew)(h:Rel T A):A^3*(cp T A)^2=0:=by
  apply LinearMap.ext
  intro x
  have hh:=target_eval_zero A T x (fun i y=>rows_evaluate_zero T A (alt_of_rel T A h) i y)
  have htwo:(2:F)=-1:=by decide
  simp [state0,P036F3EpsilonCert.eval,val,word,letter,cp,pow_succ',
    Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.sub_apply,
    LinearMap.zero_apply,map_add,map_sub,map_neg,map_smul,htwo,neg_one_smul] at hh ⊢ <;>
    linear_combination (norm:=skip) hh <;> rw [← zero_smul F x] <;> match_scalars <;> decide

end P036F3SplitUpper12
