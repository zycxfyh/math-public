import P10SharpQuotientTransfer
import P10SharpFieldTable

/-! UNCOMPILED exact eleven-coordinate rational quotient. The two
intertwining equations are finite coordinate identities, not a solver. -/
noncomputable section
namespace P10SharpQuotient
open Q0Native
open scoped BigOperators
abbrev W12:=P10SharpField.WSpace ℚ
abbrev V12:=P10SharpField.VSpace ℚ
abbrev W9:=Fin 9→ℚ
abbrev V9:=ℚ×(ℚ×W9)

def projectFun(y:W12):W9:=![
  y 0+(2733478948072346/1261156432242057:ℚ)*y 2-(10933928024288501/5044625728968228:ℚ)*y 4+(65262941532025/388046251160664:ℚ)*y 5,
  y 1-(8042038/8042077:ℚ)*y 2-(39/8042077:ℚ)*y 4,
  y 3-(4021058/4021019:ℚ)*y 5,
  y 6,y 7,y 8,y 9,y 10,y 11]
def sectionFun(y:W9):W12:=![y 0,y 1,0,y 2,0,0,y 3,y 4,y 5,y 6,y 7,y 8]
def proj:W12→ₗ[ℚ]W9 where
  toFun:=projectFun
  map_add' x y:=by funext i;fin_cases i <;> simp [projectFun,Pi.add_apply] <;> ring
  map_smul' c x:=by funext i;fin_cases i <;> simp [projectFun,Pi.smul_apply,smul_eq_mul] <;> ring
def sect:W9→ₗ[ℚ]W12 where
  toFun:=sectionFun
  map_add' x y:=by funext i;fin_cases i <;> simp [sectionFun,Pi.add_apply]
  map_smul' c x:=by funext i;fin_cases i <;> simp [sectionFun,Pi.smul_apply,smul_eq_mul]

theorem proj_sect(y:W9):proj (sect y)=y:=by
  funext i;fin_cases i <;> norm_num [proj,sect,projectFun,sectionFun]
theorem proj_J(y:W12):proj (P10SharpField.J y)=proj (P10SharpField.J (sect (proj y))):=by
  funext i;fin_cases i <;> norm_num [proj,sect,projectFun,sectionFun,P10SharpField.J] <;> ring
theorem proj_A(y:W12):proj (P10SharpField.A y)=proj (P10SharpField.A (sect (proj y))):=by
  funext i;fin_cases i <;> norm_num [proj,sect,projectFun,sectionFun,P10SharpField.A] <;> ring
theorem proj_T(y:W12):proj (P10SharpField.T 1 y)=proj (P10SharpField.T 1 (sect (proj y))):=by
  unfold P10SharpField.T
  simp only [map_add,map_smul,←proj_J,proj_sect]

#print axioms proj_sect
#print axioms proj_J
#print axioms proj_A
#print axioms proj_T
end P10SharpQuotient
