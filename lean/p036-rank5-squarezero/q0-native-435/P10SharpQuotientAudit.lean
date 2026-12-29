import P10SharpQuotientResult
open Q0Native P10SharpQuotient

#check sharp10_in_dimension11
#check dim11
#check exact_principal5
#check exact_plenary10

/-- Fixed negative mutation, not an alternative witness. The perturbation
of one projected basis column destroys the descended linear observation. -/
noncomputable def extra9:W9:=![1,0,0,0,0,0,0,0,0]
theorem perturbed_projection_residual:
    L (sect (proj (P10SharpField.eu (K:=ℚ) 2)+extra9))-
      L (P10SharpField.eu (K:=ℚ) 2)=1254557928:=by
  norm_num [extra9,L,oldObs,P10SharpField.obs3,P10SharpField.liftW,P10SharpField.eu,
    proj,sect,projectFun,sectionFun,Pi.add_apply]

#print axioms sharp10_in_dimension11
#print axioms dim11
#print axioms conditions9
#print axioms exact_principal5
#print axioms exact_plenary10
#print axioms rank_obs_descends
#print axioms obs_descends
#print axioms perturbed_projection_residual
