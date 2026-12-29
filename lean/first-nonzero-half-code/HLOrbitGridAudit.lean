import HLOrbitPreimage
open HLHalf.Fiber HLHalf.Round HLHalf.Lattice HLHalf.Scaled HLHalf.Preimage
#print axioms vectorCode_onto
#print axioms vectorCode_orbit
#print axioms zeroRows_real
#print axioms zeroCodes_real
#print axioms vectorCode_forward
#print axioms vectorCode_reverse
#print axioms roundedCode_hits_grid
#print axioms roundedCode_nonneg
#print axioms roundedCode_bounds
#print axioms approximate_onto_bounded
#print axioms round_size_le
#print axioms roundedCode_zero
example (x : Vec 0) : HLHalf.Preimage.size x = 0 := by simp [HLHalf.Preimage.size,l1]
example : floorVector (1/2) (scale (1/2) (intReal (fun _ : Fin 1 => (-3:Int)))) 0 = -3 := by
  rw [floorVector_scale (1/2) (by norm_num)]
example : signedL1 (intReal (fun _ : Fin 1 => (3:Int))) (intReal (fun _ : Fin 1 => (-3:Int))) = 0 := by
  norm_num [signedL1,l1,intReal]
