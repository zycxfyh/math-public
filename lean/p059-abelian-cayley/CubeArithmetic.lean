import RungArithmetic
namespace AbelianCayleyBound

theorem cube_growth (e k:Nat) (he:2≤e) (hk:3≤k) :
    (k+1)*(e+k+1)≤2^k*(e+1) := by
  induction k, hk using Nat.le_induction with
  | base => norm_num; omega
  | succ k hk ih =>
    rw [pow_succ]
    have H := Nat.mul_le_mul_left 2 ih
    nlinarith

theorem cube_bound_large (h e D k:Nat) (he:2≤e) (hk:3≤k)
    (hdeg:e+1≤h) (horiz:D*(e+1)<3*h) :
    (D+3*k)*(e+k+1)<3*(h*2^k) := by
  have hg:=cube_growth e k he hk
  have H:=Nat.mul_le_mul_right (e+k+1) hdeg
  have H1:=Nat.mul_lt_mul_of_pos_right horiz (show 0<e+k+1 by omega)
  have H2:=Nat.mul_le_mul_left (3*h) hg
  have H3:=Nat.mul_le_mul_left (3*k) H
  have H4:(D+3*k)*(e+k+1)*(e+1)<3*(h*2^k)*(e+1):=by
    nlinarith
  exact Nat.lt_of_mul_lt_mul_right H4

theorem cube_bound_two (h e D:Nat) (hh:5≤h) (he:2≤e)
    (hev:e%2=0) (hodd:h%2=1) (hdeg:e+1≤h) (horiz:D*(e+1)<3*h) :
    (D+6)*(e+3)<12*h := by
  by_cases he2:e=2
  · subst e; norm_num at *;omega
  by_cases he4:e=4
  · subst e
    by_cases hh5:h=5
    · subst h;norm_num at *;omega
    · have hh7:7≤h:=by omega
      norm_num at *
      omega
  have he6:6≤e:=by omega
  have Hg:3*(e+3)≤4*(e+1):=by omega
  have H:=Nat.mul_le_mul_right (e+3) hdeg
  have H1:=Nat.mul_lt_mul_of_pos_right horiz (show 0<e+3 by omega)
  have H2:=Nat.mul_le_mul_left (3*h) Hg
  have H3:=Nat.mul_le_mul_left 6 H
  have H4:(D+6)*(e+3)*(e+1)<12*h*(e+1):=by nlinarith
  exact Nat.lt_of_mul_lt_mul_right H4

theorem cube_bound (h e D k:Nat) (hh:5≤h) (he:2≤e)
    (hev:e%2=0) (hodd:h%2=1) (hdeg:e+1≤h) (horiz:D*(e+1)<3*h)
    (hk:2≤k) : (D+3*k)*(e+k+1)<3*(h*2^k) := by
  by_cases h2:k=2
  · subst k;norm_num;have H:=cube_bound_two h e D hh he hev hodd hdeg horiz;nlinarith
  · exact cube_bound_large h e D k he (by omega) hdeg horiz

#print axioms cube_growth
#print axioms cube_bound
end AbelianCayleyBound