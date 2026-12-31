import OPL154OneTailGraph
open OPL154

#print axioms binaryCode_injective
#print axioms rep_tail
#print axioms encode_tail
#print axioms decode_encode_descends
#print axioms network_respects
#print axioms dangerous_one_tail
#print axioms no_directed_cycle
#print axioms incoming_exact
#print axioms outgoing_injective
#print axioms strict_outgoing_in_fibre

example : edge ([],0) ([0],5) := ⟨0,rfl,le_rfl⟩
example : ¬edge ([],1) ([0],5) := by
  intro h
  exact (by decide : ¬ (1 : ℕ) ≤ 0) ((incoming_exact [] 0 5 ([],1)).mp h).2
example : edge ([],1) ([1],5) := ⟨1,rfl,le_rfl⟩
