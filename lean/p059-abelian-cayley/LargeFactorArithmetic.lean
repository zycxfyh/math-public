import RadiusProduct
namespace AbelianCayleyBound

-- C is a chosen vertical-plus-adjustment upper bound; these are three verified constructions.
def factorAdjustment (m q:Nat) : Nat := min (3*(3*q-1)) (min (m+2) (2*(3*q-1)+3))

theorem factorAdjustment_bounds (m q:Nat) (hq:1≤q) :
    factorAdjustment m q≤m+2 ∧ factorAdjustment m q≤6*q+1 ∧
    (q=1→factorAdjustment m q≤6) := by
  unfold factorAdjustment
  split_ands <;> omega

-- x>=5, m>=8: even the loose degree/diameter packing estimate suffices.
theorem factor_base_five (m y q C:Nat) (hm:8≤m) (hy:2≤y) (hq:1≤q)
    (hqm:q*y≤m) (hym:y≤m)
    (hC:C≤m+2) (hCq:C≤6*q+1) (hC1:q=1→C≤6) :
    (C+3)*(y+4)≤15*m := by
  by_cases h1:q=1
  · have H:=Nat.mul_le_mul_right (y+4) (show C+3≤9 by have :=hC1 h1;omega)
    omega
  · by_cases hy5:y≤5
    · have H:=Nat.mul_le_mul_right (y+4) (show C+3≤m+5 by omega)
      have H':=Nat.mul_le_mul_left (m+5) (show y+4≤9 by omega)
      nlinarith
    · have H:=Nat.mul_le_mul_right (y+4) (show C+3≤6*q+4 by omega)
      have H1:=Nat.mul_le_mul_right y (show 2≤q by omega)
      have H2:=Nat.mul_le_mul_right q (show 6≤y by omega)
      nlinarith

theorem factor_strict_general (h x f m y q C D:Nat)
    (hm:8≤m) (hx:5≤x) (hh:x≤h) (hy:y=f+1) (hy2:2≤y)
    (hq:1≤q) (hqm:q*y≤m) (hym:y≤m)
    (hC:C≤m+2) (hCq:C≤6*q+1) (hC1:q=1→C≤6) (hD:D*x<3*h) :
    (D+C)*(x+f)<3*h*m := by
  have H:=factor_base_five m y q C hm hy2 hq hqm hym hC hCq hC1
  have H1:=Nat.mul_le_mul_right f hx
  have H2:5*(x+f)≤x*(y+4):=by nlinarith
  have H3:=Nat.mul_le_mul_left (C+3) H2
  have H4:=Nat.mul_le_mul_right x H
  have H5:(C+3)*(x+f)≤3*m*x:=by nlinarith
  have H6:=Nat.mul_lt_mul_of_pos_right hD (show 0<x+f by omega)
  have H7:=Nat.mul_le_mul_left h H5
  have H8:=Nat.mul_le_mul_right (C*(x+f)) hh
  have H9:(D+C)*(x+f)*x<3*h*m*x:=by nlinarith
  exact Nat.lt_of_mul_lt_mul_right H9

-- e=2 and h>=5, m>=8: strict with exact integer horizontal D<=h-1.
theorem factor_base_hfive (m y q C:Nat) (hm:8≤m) (hy:2≤y) (hq:1≤q)
    (hqm:q*y≤m) (hym:y≤m)
    (hC:C≤m+2) (hCq:C≤6*q+1) (hC1:q=1→C≤6) :
    (C+4)*(y+2)<15*m := by
  by_cases h1:q=1
  · have H:=Nat.mul_le_mul_right (y+2) (show C+4≤10 by have :=hC1 h1;omega)
    omega
  · by_cases hy5:y≤5
    · have H:=Nat.mul_le_mul_right (y+2) (show C+4≤m+6 by omega)
      have H':=Nat.mul_le_mul_left (m+6) (show y+2≤7 by omega)
      nlinarith
    · have H:=Nat.mul_le_mul_right (y+2) (show C+4≤6*q+5 by omega)
      have H1:=Nat.mul_le_mul_right y (show 2≤q by omega)
      have H2:=Nat.mul_le_mul_right q (show 6≤y by omega)
      nlinarith

theorem factor_degree_two_strict (h f m y q C D:Nat)
    (hm:8≤m) (hh:5≤h) (hy:y=f+1) (hy2:2≤y)
    (hq:1≤q) (hqm:q*y≤m) (hym:y≤m)
    (hC:C≤m+2) (hCq:C≤6*q+1) (hC1:q=1→C≤6) (hD:D*3<3*h) :
    (D+C)*(3+f)<3*h*m := by
  have H:=factor_base_hfive m y q C hm hy2 hq hqm hym hC hCq hC1
  obtain ⟨a,ha⟩:=Nat.exists_eq_add_of_le hh
  have HD:D≤a+4:=by omega
  have H1:=Nat.mul_le_mul_right (3+f) HD
  have H2:=Nat.mul_le_mul_left a (show 3+f≤3*m by omega)
  nlinarith

-- The sole hardest horizontal triangle (h=x=3): weak for m>=19,
-- strict for m>=25. This is a sufficient threshold, not the optimum theorem.
theorem triangle_factor_bounds (m y q C:Nat) (hm:19≤m) (hy:2≤y) (hq:1≤q)
    (hqm:q*y≤m) (hym:y≤m) (hmq:m<(q+1)*y)
    (hC:C≤m+2) (hCq:C≤6*q+1) (hC1:q=1→C≤6) :
    (C+2)*(y+2)≤9*m ∧ (25≤m→(C+2)*(y+2)<9*m) := by
  by_cases h1:q=1
  · have H:=Nat.mul_le_mul_right (y+2) (show C+2≤8 by have :=hC1 h1;omega)
    omega
  · by_cases hy5:y≤5
    · have H:=Nat.mul_le_mul_right (y+2) (show C+2≤m+4 by omega)
      have H':=Nat.mul_le_mul_left (m+4) (show y+2≤7 by omega)
      constructor <;> (first | nlinarith | (intro hm25; nlinarith))
    · by_cases hy6:y=6
      · subst y
        have H:=Nat.mul_le_mul_right 8 (show C+2≤6*q+3 by omega)
        by_cases hq3:q=3
        · subst q;omega
        · by_cases hq4:q=4
          · subst q;omega
          · have hq5:5≤q:=by omega
            omega
      · have hy7:7≤y:=by omega
        by_cases hq2:q=2
        · subst q
          have H:=Nat.mul_le_mul_right (y+2) (show C+2≤15 by omega)
          by_cases hy9:y≤9
          · constructor <;> (first | nlinarith | (intro hm25; nlinarith))
          · by_cases hy10:y=10
            · subst y;omega
            · have hy11:11≤y:=by omega
              constructor <;> (first | nlinarith | (intro hm25; nlinarith))
        · by_cases hq3:q=3
          · subst q
            have H:=Nat.mul_le_mul_right (y+2) (show C+2≤21 by omega)
            by_cases hy7':y=7
            · subst y;omega
            · have hy8:8≤y:=by omega
              constructor <;> (first | nlinarith | (intro hm25; nlinarith))
          · have hq4:4≤q:=by omega
            have H:=Nat.mul_le_mul_right (y+2) (show C+2≤6*q+3 by omega)
            have H1:=Nat.mul_le_mul_right y hq4
            have H2:=Nat.mul_le_mul_right q hy7
            -- 3q*y-3y-12q-6 >0 follows from y>=7,q>=4:
            -- (3q-3)y>=7(3q-3), and 9q>=36>27.
            have H3:=Nat.mul_le_mul_right (3*q-3) hy7
            have He:(3*q-3)+3=3*q:=by omega
            have H4:=Nat.mul_le_mul_right y (show 3≤3*q by omega)
            constructor <;> (first | nlinarith | (intro hm25; nlinarith))

theorem large_factor_numeric (h x f m q C D:Nat)
    (hh:3≤h) (hx:3≤x) (hxo:x%2=1) (hho:h%2=1) (hxh:x≤h)
    (hf:1≤f) (hm:19≤m ∨ (5≤h ∧ 8≤m))
    (hq:1≤q) (hqm:q*(f+1)≤m) (hfm:f+1≤m) (hmq:m<(q+1)*(f+1))
    (hC:C≤m+2) (hCq:C≤6*q+1) (hC1:q=1→C≤6) (hD:D*x<3*h) :
    (D+C)*(x+f)≤3*h*m ∧ ((5≤h ∨ 25≤m)→(D+C)*(x+f)<3*h*m) := by
  have hm8:8≤m:=by omega
  by_cases hx5:5≤x
  · have H:=factor_strict_general h x f m (f+1) q C D hm8 hx5 hxh rfl (by omega)
      hq hqm hfm hC hCq hC1 hD
    exact ⟨H.le,fun _=>H⟩
  have hx3:x=3:=by omega
  subst x
  by_cases hh5:5≤h
  · have H:=factor_degree_two_strict h f m (f+1) q C D hm8 hh5 rfl (by omega)
      hq hqm hfm hC hCq hC1 hD
    exact ⟨H.le,fun _=>H⟩
  have hh3:h=3:=by omega
  subst h
  have hm19:19≤m:=by omega
  have HD:D≤2:=by omega
  have H:=triangle_factor_bounds m (f+1) q C hm19 (by omega) hq hqm hfm hmq hC hCq hC1
  have H':(D+C)*(3+f)≤(C+2)*(f+1+2):=by
    have H0:=Nat.mul_le_mul_right (3+f) (show D+C≤C+2 by omega)
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using H0
  refine ⟨?_,?_⟩
  · omega
  · intro hstrict
    have H25:=H.2 (by omega)
    omega

#print axioms large_factor_numeric
#print axioms factorAdjustment_bounds
#print axioms factor_strict_general
#print axioms factor_degree_two_strict
#print axioms triangle_factor_bounds
end AbelianCayleyBound