import CayleySplitting
namespace AbelianCayleyBound

-- Arithmetic: h odd, e even, h≥5, horizontal degree e.
-- t is the existing strict horizontal length bound.
theorem rung_bound (h e D:Nat) (hh:5≤h) (he:2≤e)
    (heven:e%2=0) (hodd:h%2=1) (hdeg:e+1≤h)
    (horiz:D*(e+1)<3*h) : (D+3)*(e+2)≤6*h := by
  by_cases h1:h=e+1
  · have he4:4≤e:=by omega
    have hD:D≤2:=by
      by_contra hn
      have H:=Nat.mul_le_mul_right (e+1) (show 3≤D by omega)
      omega
    have H:=Nat.mul_le_mul_right (e+2) (show D+3≤5 by omega)
    nlinarith
  · by_cases h3:h=e+3
    · by_cases e2:e=2
      · subst e
        norm_num at *
        omega
      · by_cases e4:e=4
        · subst e
          norm_num at *
          omega
        · have he6:6≤e:=by omega
          have hD:D≤3:=by
            by_contra hn
            have H:=Nat.mul_le_mul_right (e+1) (show 4≤D by omega)
            nlinarith
          have H:=Nat.mul_le_mul_right (e+2) (show D+3≤6 by omega)
          nlinarith
    · have hm:e+5≤h:=by omega
      have hA:(e+1)*(e+2)≤h*e:=by
        have H:=Nat.mul_le_mul_right e hm
        nlinarith
      -- Multiply desired inequality by (e+1). Use horizontal strict bound
      -- and e*h >= (e+1)*(e+2). Cancels a positive factor.
      have H1:=Nat.mul_lt_mul_of_pos_right horiz (show 0<e+2 by omega)
      have H2:3*((e+1)*(e+2))≤3*(h*e):=Nat.mul_le_mul_left _ hA
      have H3:(D+3)*(e+2)*(e+1)≤6*h*(e+1):=by
        nlinarith
      exact Nat.le_of_mul_le_mul_right H3 (by omega)

#print axioms rung_bound
end AbelianCayleyBound
