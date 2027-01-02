/-
  P032 candidate, UNCOMPILED. Independent literal consumer checks and
  exact terminal axiom requests. The negative source is separate.
-/
module
public import P032KoszulModel

@[expose] public section
noncomputable section
namespace P032Taylor.FibreKoszul

def controlA : H ℚ := H.wt1 (Pi.single 0 1)
def controlB : H ℚ := H.wt1 (Pi.single 1 1)
def controlTop : H ℚ := H.wt2 1

theorem control_ab_top : (controlA*controlB).top=1 := by
  simp [controlA,controlB,H.wt1,Pi.single_apply]

theorem control_ba_top : (controlB*controlA).top=(-1:ℚ) := by
  simp [controlA,controlB,H.wt1,Pi.single_apply]

theorem control_top_weight :
    H.homogeneous 2 controlTop ∧ homPart 2 controlTop := by
  simp [H.homogeneous,homPart,controlTop,H.wt2]

def controlLastLetter : H ℚ := H.wt1 (Pi.single 5 1)

theorem control_last_degree :
    H.homogeneous 1 controlLastLetter ∧ homPart 3 controlLastLetter := by
  constructor
  · simp [H.homogeneous,controlLastLetter,H.wt1]
  · refine ⟨by simp [controlLastLetter,H.wt1],?_,by simp [controlLastLetter,H.wt1]⟩
    intro i hi
    fin_cases i <;> simp_all [controlLastLetter,H.wt1,letterDegree,Pi.single_apply]

theorem native_model_consumer : ExplicitKoszulDGModel := actual_koszul_model


end P032Taylor.FibreKoszul
