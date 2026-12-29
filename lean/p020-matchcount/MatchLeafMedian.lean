import MatchLeafCount
namespace MatchingCount.DenseLeaf

def M (r s : Nat) : Nat :=
  Nat.choose (2*r+s) r * Nat.choose (r+s) s * 2^s

def D (r s : Nat) : Nat := Nat.factorial r * Nat.factorial r * Nat.factorial s

theorem D_pos (r s : Nat) : 0<D r s := by
  unfold D
  positivity

theorem M_factorial (r s : Nat) :
    M r s * D r s = Nat.factorial (2*r+s)*2^s := by
  have h1 := Nat.choose_mul_factorial_mul_factorial (show r≤2*r+s by omega)
  have h2 := Nat.choose_mul_factorial_mul_factorial (show s≤r+s by omega)
  have he1 : 2*r+s-r=r+s := by omega
  have he2 : r+s-s=r := by omega
  rw [he1] at h1
  rw [he2] at h2
  unfold M D
  calc
    _ = (Nat.choose (2*r+s) r * Nat.factorial r)*
        (Nat.choose (r+s) s*Nat.factorial s*Nat.factorial r)*2^s := by ring
    _ = _ := by rw [h2,h1]

def mult4 (m : Nat) : Nat := (m+1)*(m+2)*(m+3)*(m+4)
def denStep (r s : Nat) : Nat := (r+1)^2*(s+1)*(s+2)

theorem D_step (r s : Nat) : D (r+1) (s+2)=denStep r s*D r s := by
  unfold D denStep
  rw [Nat.factorial_succ r,Nat.factorial_succ (s+1),Nat.factorial_succ s]
  ring

theorem M_step (r s : Nat) :
    M (r+1) (s+2)*denStep r s=4*mult4 (2*r+s)*M r s := by
  let m:=2*r+s
  apply Nat.eq_of_mul_eq_mul_right (D_pos r s)
  calc
    _ = M (r+1) (s+2)*D (r+1) (s+2) := by rw [D_step]; ring
    _ = Nat.factorial (m+4)*2^(s+2) := by
      rw [M_factorial]
      have h:2*(r+1)+(s+2)=m+4:=by dsimp [m]; omega
      rw [h]
    _ = 4*mult4 m*(Nat.factorial m*2^s) := by
      rw [Nat.factorial_succ (m+3),Nat.factorial_succ (m+2),
        Nat.factorial_succ (m+1),Nat.factorial_succ m,pow_add]
      unfold mult4
      ring
    _ = _ := by dsimp [m]; rw [← M_factorial]; ring

theorem step_poly (t b : Nat) (hb1 : 1≤b) (hb4 : b≤4) :
    (2*(t+1)+(2*t+b)+4)*mult4 (2*(t+1)+(2*t+b)) ≥
      64*(2*(t+1)+(2*t+b))*denStep (t+1) (2*t+b) := by
  unfold mult4 denStep
  interval_cases b
  · have H : (2*(t+1)+(2*t+1)+4)*((2*(t+1)+(2*t+1)+1)*(2*(t+1)+(2*t+1)+2)*
        (2*(t+1)+(2*t+1)+3)*(2*(t+1)+(2*t+1)+4)) =
      64*(2*(t+1)+(2*t+1))*((t+1+1)^2*(2*t+1+1)*(2*t+1+2))+
        (1272+2792*t+1968*t^2+448*t^3) := by ring
    omega
  · have H : (2*(t+1)+(2*t+2)+4)*((2*(t+1)+(2*t+2)+1)*(2*(t+1)+(2*t+2)+2)*
        (2*(t+1)+(2*t+2)+3)*(2*(t+1)+(2*t+2)+4)) =
      64*(2*(t+1)+(2*t+2))*((t+1+1)^2*(2*t+2+1)*(2*t+2+2))+
        (1152+1920*t+1056*t^2+192*t^3) := by ring
    omega
  · have H : (2*(t+1)+(2*t+3)+4)*((2*(t+1)+(2*t+3)+1)*(2*(t+1)+(2*t+3)+2)*
        (2*(t+1)+(2*t+3)+3)*(2*(t+1)+(2*t+3)+4)) =
      64*(2*(t+1)+(2*t+3))*((t+1+1)^2*(2*t+3+1)*(2*t+3+2))+
        (1616+2376*t+1168*t^2+192*t^3) := by ring
    omega
  · have H : (2*(t+1)+(2*t+4)+4)*((2*(t+1)+(2*t+4)+1)*(2*(t+1)+(2*t+4)+2)*
        (2*(t+1)+(2*t+4)+3)*(2*(t+1)+(2*t+4)+4)) =
      64*(2*(t+1)+(2*t+4))*((t+1+1)^2*(2*t+4+1)*(2*t+4+2))+
        (4320+6128*t+2880*t^2+448*t^3) := by ring
    omega

theorem M_step_monotone (r s : Nat)
    (h : 64*(2*r+s)*denStep r s≤(2*r+s+4)*mult4 (2*r+s)) :
    256*(2*r+s)*M r s≤(2*r+s+4)*M (r+1) (s+2) := by
  have hd : 0<denStep r s := by unfold denStep; positivity
  apply Nat.le_of_mul_le_mul_right _ hd
  calc
    _ = (64*(2*r+s)*denStep r s)*(4*M r s) := by ring
    _ ≤ ((2*r+s+4)*mult4 (2*r+s))*(4*M r s) := Nat.mul_le_mul_right _ h
    _ = (2*r+s+4)*(4*mult4 (2*r+s)*M r s) := by ring
    _ = _ := by rw [← M_step r s]; ring

theorem M_dense_base (t b : Nat) (hb1 : 1≤b) (hb4 : b≤4) :
    2^(2*(2*(t+1)+(2*t+b))-1) < (2*(t+1)+(2*t+b))*M (t+1) (2*t+b) := by
  induction t with
  | zero =>
    interval_cases b <;> decide
  | succ t ih =>
    have H := M_step_monotone (t+1) (2*t+b) (step_poly t b hb1 hb4)
    have H2 := Nat.mul_lt_mul_of_pos_left ih (by decide : 0<256)
    have E1: t+1+1=t+2:=by omega
    have E2: 2*(t+1)+b=(2*t+b)+2:=by omega
    have E3: 2*(2*(t+1+1)+(2*(t+1)+b))-1 =
        (2*(2*(t+1)+(2*t+b))-1)+8:=by omega
    rw [E3,pow_add]
    change 2^(2*(2*(t+1)+(2*t+b))-1)*256 < _
    rw [E2]
    have E4 : 2*(t+1+1)+(2*t+b+2)=2*(t+1)+(2*t+b)+4:=by omega
    rw [E4]
    exact (by simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using H2 : 2^(2*(2*(t+1)+(2*t+b))-1)*256 <
      256*(2*(t+1)+(2*t+b))*M (t+1) (2*t+b)).trans_le H

#print axioms M_factorial
#print axioms M_step
#print axioms M_dense_base
end MatchingCount.DenseLeaf

