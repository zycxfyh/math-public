import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace AbelianCayleyBound

-- d denotes delta+1, not the directed diameter. Integer strict bound.
def steps (n d : Nat) := (3*n-1)/d

theorem steps_ge_two (n d:Nat) (hd:0<d) (h:n≥d) : 2≤steps n d := by
  unfold steps
  exact (Nat.le_div_iff_mul_le hd).mpr (by omega)

theorem strict_floor_contradiction (n d:Nat) (hd:0<d) (hn:0<n) :
    ¬ (steps n d+1)*d<3*n := by
  unfold steps
  intro H
  have H2:=Nat.mod_add_div (3*n-1) d
  have H3:=Nat.mod_lt (3*n-1) hd
  have H4: (3*n-1)/d*d=d*((3*n-1)/d):=Nat.mul_comm _ _
  rw [Nat.add_mul,one_mul,H4] at H
  omega

theorem quotient_arithmetic (q b t:Nat) (hb:2≤b) (ht:2≤t)
    (hq:t*(b-1)+2≤q) : (t+1)*(2*b-1)<3*q := by
  obtain ⟨B,rfl⟩:=Nat.exists_eq_add_of_le hb
  obtain ⟨T,rfl⟩:=Nat.exists_eq_add_of_le ht
  have h1:(2+B)-1=B+1:=by omega
  have h2:2*(2+B)-1=2*B+3:=by omega
  rw [h1] at hq
  rw [h2]
  nlinarith [Nat.zero_le (T*B)]

-- Kneser and coset cardinalities supply the hypotheses; this lemma does not assert
-- they hold for arbitrary Cayley graphs before those hypotheses have been derived.
theorem impossible_proper_sum (n d h q b:Nat)
    (hd:0<d) (hdn:d≤n) (hh:0<h)
    (hn:n=q*h) (hb:2≤b)
    (hdegree:d≤(2*b-1)*h)
    (hK:steps n d*(b-1)+2≤q) : False := by
  let t:=steps n d
  have ht:2≤t:=steps_ge_two n d hd hdn
  have H:=quotient_arithmetic q b t hb ht hK
  have Hmul:((t+1)*(2*b-1))*h<(3*q)*h:=Nat.mul_lt_mul_of_pos_right H hh
  have Hleft:(t+1)*d≤(t+1)*((2*b-1)*h):=Nat.mul_le_mul_left _ hdegree
  rw [Nat.mul_assoc] at Hmul
  have Hstrict:(t+1)*d<3*n:=by
    calc
      _≤_:=Hleft
      _<(3*q)*h:=Hmul
      _=3*n:=by rw [hn];ring
  exact strict_floor_contradiction n d hd (by omega) Hstrict

#print axioms steps_ge_two
#print axioms strict_floor_contradiction
#print axioms quotient_arithmetic
#print axioms impossible_proper_sum
end AbelianCayleyBound
