/- Fresh candidate audit of actual signed unshuffle / convolution test model.
Does not assert a Hopf algebra, universal PBW, or strict Koszul presentation. -/
import P032WordConvolution
open P032.Shuffle
namespace P032.ConvolutionAudit

example (α : Type*) (a : α) (f : List α→List α→ℤ) :
    biEval (unshuffle [a,a]) f=f [a,a] []+f [] [a,a] :=
  unshuffle_odd_square a f

example (α : Type*) (w : List α) (hw : w≠[]) (f : List α→ℤ) :
    antiConv w f=0 := antiConv_positive w hw f

example (α : Type*) (L : α→Bool) (w : List α) (f : List α→ℤ) :
    weightedConv (countWeight L) w f=eval (dynkin L w) f :=
  weightedConv_dynkin L w f

/-- The empty word is not covered by positive-word antipode cancellation. -/
theorem empty_unit_control (α : Type*) (f : List α→ℤ) :
    antiConv [] f=f [] := by
  simp [antiConv,biEval,unshuffle,antiSign]

/-- The mixed ordered pair of the repeated odd square cancels. This
coefficient test would return 2 with unsigned interleavings. -/
theorem repeated_mixed_control :
    biEval (unshuffle [true,true])
      (fun u v=>if u=[true] ∧ v=[true] then 1 else 0)=0 := by
  rw [unshuffle_odd_square] <;> decide
/-- The actual Euler-weight convolution gives the odd bracket coefficient
2, not zero as in an ordinary commutator. -/
theorem weighted_odd_control :
    weightedConv (countWeight id) [true,true] (fun _=>1)=2 := by
  rw [weightedConv_dynkin]
  simpa using dynkin_odd_square id true rfl (fun _=>1)

#print axioms unshuffle_eval_cons
#print axioms unshuffle_support_length
#print axioms unshuffle_letter
#print axioms unshuffle_odd_square
#print axioms unshuffle_two
#print axioms antiConv_positive
#print axioms weightedConv_dynkin
#print axioms empty_unit_control
#print axioms repeated_mixed_control
#print axioms weighted_odd_control
end P032.ConvolutionAudit