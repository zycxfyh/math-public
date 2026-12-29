import PairedVertical
namespace AbelianCayleyBound

def improvedFactorD (m f:Nat) : Nat :=
  let q:=m/(f+1)
  if f+1=m then 1 else if q=1 then 2 else 3*q-3+min 2 (m%(f+1))

def smallFactorCost (m f:Nat) : Nat :=
  let d:=improvedFactorD m f
  min (pairedCost d) (min (m+2) (2*d+3))

-- Bounded arithmetic over possible integer degree and order, not graph enumeration.
theorem triangle_small_scalar : ∀m f:Fin 19,4≤m.val→1≤f.val→f.val<m.val→
    (2+smallFactorCost m.val f.val)*(3+f.val)≤9*m.val := by decide

-- For h>=5, fill the gap 3<=m<8. Complete factors use the witnessed diameter one.
def smallRegularCost (m f:Nat) : Nat :=
  if f+1=m then 3 else factorAdjustment m (m/(f+1))

theorem small_regular_cases (m f:Fin 8) (hm:3≤m.val) (hf:1≤f.val) (hfm:f.val<m.val) :
    smallRegularCost m.val f.val≤m.val+2 ∧
    (f.val+1=m.val→smallRegularCost m.val f.val≤3) ∧
    (f.val+1<m.val→
     ((smallRegularCost m.val f.val+3)*(f.val+5)≤15*m.val ∨
       (m.val=3 ∧ f.val=1 ∧ smallRegularCost m.val f.val≤5) ∨
       (m.val=4 ∧ f.val=2 ∧ smallRegularCost m.val f.val≤6))) ∧
    (smallRegularCost m.val f.val+4)*(f.val+3)<15*m.val := by
  have H:∀m f:Fin 8,3≤m.val→1≤f.val→f.val<m.val→
      smallRegularCost m.val f.val≤m.val+2 ∧
      (f.val+1=m.val→smallRegularCost m.val f.val≤3) ∧
      (f.val+1<m.val→
       ((smallRegularCost m.val f.val+3)*(f.val+5)≤15*m.val ∨
         (m.val=3 ∧ f.val=1 ∧ smallRegularCost m.val f.val≤5) ∨
         (m.val=4 ∧ f.val=2 ∧ smallRegularCost m.val f.val≤6))) ∧
      (smallRegularCost m.val f.val+4)*(f.val+3)<15*m.val := by decide
  exact H m f hm hf hfm

theorem strict_cost_sufficient (h x f m C D:Nat) (hx:0<x) (hh:x≤h)
    (hD:D*x<3*h) (hC:(C+3)*(x+f)≤3*m*x) :
    (D+C)*(x+f)<3*h*m := by
  have H1:=Nat.mul_lt_mul_of_pos_right hD (show 0<x+f by omega)
  have H2:=Nat.mul_le_mul_left h hC
  have H3:=Nat.mul_le_mul_right (C*(x+f)) hh
  have H4:(D+C)*(x+f)*x<3*h*m*x:=by nlinarith
  exact Nat.lt_of_mul_lt_mul_right H4

theorem small_regular_numeric (h x f m D:Nat) (hh:5≤h) (hx:3≤x)
    (hxo:x%2=1) (hho:h%2=1) (hxh:x≤h) (hm:3≤m) (hm8:m<8)
    (hf:1≤f) (hfm:f<m) (hD:D*x<3*h) :
    (D+smallRegularCost m f)*(x+f)<3*h*m := by
  let C:=smallRegularCost m f
  have H:=small_regular_cases (⟨m,hm8⟩:Fin 8) (⟨f,by omega⟩:Fin 8) hm hf hfm
  change C≤m+2 ∧ (f+1=m→C≤3) ∧
    (f+1<m→((C+3)*(f+5)≤15*m ∨ (m=3∧f=1∧C≤5) ∨ (m=4∧f=2∧C≤6))) ∧
    (C+4)*(f+3)<15*m at H
  have H5:=H.2.2.2
  by_cases hx3:x=3
  · subst x
    obtain ⟨a,ha⟩:=Nat.exists_eq_add_of_le hh
    have HD:D≤a+4:=by omega
    have H1:=Nat.mul_le_mul_right (3+f) HD
    have H2:=Nat.mul_le_mul_left a (show 3+f≤3*m by omega)
    change (D+C)*(3+f)<3*h*m
    nlinarith
  have hx5:5≤x:=by omega
  by_cases hcomp:f+1=m
  · have H3:=H.2.1 hcomp
    have H1:=Nat.mul_le_mul_right (x+f) (show C+3≤6 by omega)
    have H2:=Nat.mul_le_mul_right (m-2) hx5
    have H3':(m-2)+2=m:=by omega
    apply strict_cost_sufficient h x f m C D (by omega) hxh hD
    nlinarith
  · rcases H.2.2.1 (by omega) with hbase|⟨hm3,hf1,hC5⟩|⟨hm4,hf2,hC6⟩
    · have H1:=Nat.mul_le_mul_right f hx5
      have H2:5*(x+f)≤x*(f+5):=by nlinarith
      have H3:=Nat.mul_le_mul_left (C+3) H2
      have H4:=Nat.mul_le_mul_right x hbase
      apply strict_cost_sufficient h x f m C D (by omega) hxh hD
      nlinarith
    · subst m;subst f
      by_cases heq:h=x
      · subst h
        have hd2:D≤2:=by
          by_contra! hn
          have H:=Nat.mul_le_mul_right x hn
          omega
        have H:=Nat.mul_le_mul_right (x+1) (show D+C≤7 by omega)
        change (D+C)*(x+1)<3*x*3
        omega
      · have hh2:x+2≤h:=by omega
        have H1:=Nat.mul_lt_mul_of_pos_right hD (show 0<x+1 by omega)
        have H2:=Nat.mul_le_mul_right (x+1) (show C≤5 from hC5)
        have H3:=Nat.mul_le_mul_right x H2
        have H4:=Nat.mul_le_mul_right (2*x-1) hh2
        have H5:(2*x-1)+1=2*x:=by omega
        have H6:5*x*(x+1)≤3*h*(2*x-1):=by nlinarith
        have H7:(D+C)*(x+1)*x<3*h*3*x:=by nlinarith
        exact Nat.lt_of_mul_lt_mul_right H7
    · subst m;subst f
      by_cases heq:h=x
      · subst h
        have hd2:D≤2:=by
          by_contra! hn
          have H:=Nat.mul_le_mul_right x hn
          omega
        have H:=Nat.mul_le_mul_right (x+2) (show D+C≤8 by omega)
        change (D+C)*(x+2)<3*x*4
        omega
      · have hh2:x+2≤h:=by omega
        have H1:=Nat.mul_lt_mul_of_pos_right hD (show 0<x+2 by omega)
        have H2:=Nat.mul_le_mul_right (x+2) (show C≤6 from hC6)
        have H3:=Nat.mul_le_mul_right x H2
        have H4:=Nat.mul_le_mul_right (3*x-2) hh2
        have H5:(3*x-2)+2=3*x:=by omega
        have H6:6*x*(x+2)≤3*h*(3*x-2):=by nlinarith
        have H7:(D+C)*(x+2)*x<3*h*4*x:=by nlinarith
        exact Nat.lt_of_mul_lt_mul_right H7

#print axioms triangle_small_scalar
#print axioms small_regular_cases
#print axioms small_regular_numeric
end AbelianCayleyBound