/- Fresh independent import audit of the signed word identities only.
No assertion of associative algebra, super PBW, or strict Koszul resolution. -/
import P032DynkinWitness
open P032.Shuffle
namespace P032.WordAudit

example (u v : List Bool) (f : List Bool→ℤ) :
    eval (shuffle (true::u) (false::v)) (cutWeight true f) =
      eval (shuffle u (false::v)) f := by
  simpa using contraction_leibniz true true false u v f

example (a : Bool) (f : List Bool→ℤ) :
    eval (shuffle [a] [a]) f=0 :=
  odd_self_cancel a f

example (n : ℕ) :
    eval (dynkin id (List.replicate n false++[true])) (terminalWeight true)=1 :=
  dynkin_repeated_nonzero id false true (by decide) rfl n

example (n : ℕ) :
    eval (dynkin id (List.replicate n true++[false])) (terminalWeight false)=0 :=
  dynkin_repeated_discarded id true false rfl n

/-- Three equal-spectrum outputs are distinct: the super bracket of
one odd letter with itself is twice its word, but its shuffle square is zero. -/
theorem signed_square_control :
    eval (shuffle [true] [true]) (fun _=>1)=0 ∧
    eval (dynkin id [true,true]) (fun _=>1)=2 := by
  constructor
  · exact odd_self_cancel true _
  · simpa using dynkin_odd_square id true rfl (fun _=>1)

#print axioms contraction_leibniz
#print axioms terminal_closed
#print axioms odd_self_cancel
#print axioms poly_prefix_kernel
#print axioms dynkin_last_zero
#print axioms empty_prefix_negative
#print axioms dynkin_repeated_nonzero
#print axioms dynkin_repeated_discarded
#print axioms signed_square_control
end P032.WordAudit
