import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace SparsePartition
def q (m x : ℤ) : ℤ := x * (m-x)
def f (m x : ℤ) : ℤ := q m x ^ 2
def delta (m x : ℤ) : ℤ := f m (x+1) - f m x
def central (m x : ℤ) : Prop := m^2+1 ≤ 6*q m x
lemma q_nonneg {m x : ℤ} (hx : 0 ≤ x) (hm : x ≤ m) : 0 ≤ q m x :=
  mul_nonneg hx (sub_nonneg.mpr hm)
lemma q_strict {m x y : ℤ} (hx : x < y) (hy : 2*y ≤ m) : q m x < q m y := by
  have h₁ : 0 < y-x := by omega
  have h₂ : 0 < m-x-y := by omega
  have h := mul_pos h₁ h₂
  unfold q
  linarith only [show (y-x)*(m-x-y) = y*(m-y)-x*(m-x) by ring, h]
lemma q_mono {m x y : ℤ} (hx : x ≤ y) (hy : 2*y ≤ m) : q m x ≤ q m y := by
  rcases lt_or_eq_of_le hx with h|rfl
  · exact (q_strict h hy).le
  · rfl
lemma f_strict {m x y : ℤ} (hx : 0 ≤ x) (hxy : x < y) (hy : 2*y ≤ m) :
    f m x < f m y := by
  have hq := q_strict hxy hy
  have hn := q_nonneg hx (show x≤m by omega)
  have hp := mul_pos (show 0 < q m y-q m x by omega) (show 0 < q m y+q m x by omega)
  unfold f
  nlinarith only [hp]
lemma f_mono {m x y : ℤ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : 2*y ≤ m) :
    f m x ≤ f m y := by
  rcases lt_or_eq_of_le hxy with h|rfl
  · exact (f_strict hx h hy).le
  · rfl
lemma f_complement (m x : ℤ) : f m (m-x) = f m x := by unfold f q; ring
lemma f_zero (m : ℤ) : f m 0 = 0 := by simp [f,q]
lemma f_full (m : ℤ) : f m m = 0 := by simp [f,q]
lemma delta_second (m x : ℤ) :
    delta m x - delta m (x-1) = 2*(m^2+1-6*q m x) := by unfold delta f q; ring

lemma d_anti (m : ℤ) (a b : ℕ) (hab : a ≤ b)
    (h : ∀ t : ℕ, a < t → t ≤ b → central m t) :
    delta m b ≤ delta m a := by
  induction b with
  | zero =>
    have : a=0 := by omega
    subst a; simp
  | succ b ih =>
    by_cases he : a=b+1
    · subst a; rfl
    · have ha : a≤b := by omega
      have hp := ih ha (fun t ht htb => h t ht (by omega))
      have hs := delta_second m (↑b+1 : ℤ)
      have hh := h (b+1) (by omega) (by omega)
      unfold central at hh
      push_cast at hs hh ⊢
      have hh' : (0 : ℤ) ≤ 6*q m (↑b+1)- (m^2+1) := by omega
      rw [show (↑b+1-1 : ℤ)=↑b by omega] at hs
      omega
lemma d_strict (m : ℤ) (a b : ℕ) (hab : a < b)
    (h : ∀ t : ℕ, a < t → t ≤ b → ¬ central m t) :
    delta m a < delta m b := by
  induction b with
  | zero => omega
  | succ b ih =>
    have hs := delta_second m (↑b+1 : ℤ)
    have hh := h (b+1) (by omega) (by omega)
    unfold central at hh
    push_cast at hs hh ⊢
    rw [show (↑b+1-1 : ℤ)=↑b by omega] at hs
    have hd : delta m b < delta m (↑b+1) := by omega
    by_cases he : a=b
    · simpa [he] using hd
    · have ha : a<b := by omega
      exact (ih ha (fun t ht htb => h t ht (by omega))).trans hd

lemma central_nonzero {m : ℤ} {x : ℕ} (h : central m x) : 0 < x := by
  by_contra hn
  have hz : x=0 := by omega
  simp [hz, central, q] at h
  nlinarith [sq_nonneg m]

lemma central_exchange (m : ℤ) (x y : ℕ) (hxy : y≤x)
    (hx : 2*(x:ℤ)≤m) (hc : central m y) :
    f m (↑x+1)+f m (↑y-1) ≤ f m x+f m y := by
  have hypos := central_nonzero hc
  have ha : y-1≤x := by omega
  have h := d_anti m (y-1) x ha (by
    intro t ht htx
    have hyt : (y:ℤ)≤t := by omega
    have htm : 2*(t:ℤ)≤m := by omega
    have hq := q_mono hyt htm
    unfold central at hc ⊢
    omega)
  rw [Int.ofNat_sub (by omega : 1≤y)] at h
  norm_num at h
  unfold delta at h
  rw [show ((y:ℤ)-1+1)=y by omega] at h
  omega

lemma tail_exchange (m : ℤ) (x y : ℕ) (hxy : x+1<y)
    (hy : 2*(y:ℤ)≤m) (hc : ¬ central m y) :
    f m (↑x+1)+f m (↑y-1) < f m x+f m y := by
  have h := d_strict m x (y-1) (by omega) (by
    intro t hxt hty
    have ht : (t:ℤ)≤y := by omega
    have hq := q_mono ht hy
    unfold central at hc ⊢
    omega)
  rw [Int.ofNat_sub (by omega : 1≤y)] at h
  norm_num at h
  unfold delta at h
  rw [show ((y:ℤ)-1+1)=y by omega] at h
  omega

end SparsePartition
