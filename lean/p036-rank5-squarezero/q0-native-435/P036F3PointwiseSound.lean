import P036F3PointwiseCert
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum

/- UNCOMPILED candidate. No new certificate arithmetic. The reflection boundary
   is ordinary list-polynomial evaluation into an arbitrary noncommutative
   F3-algebra with a central scalar map. -/
namespace P036F3PointwiseSound
open P036F3PointwiseCert

variable {R : Type*} [Ring R] [Algebra F R]

abbrev sc (c : F) : R := algebraMap F R c

def ev (X : R) : P → R
  | [] => 0
  | a :: as => sc a + X * ev X as

theorem scalar_move (a : F) (x : R) : x * (sc a : R) = sc a * x :=
  (Algebra.commutes a x).symm

theorem ev_intertwine (L X Y : R) (h : L * X = Y * L) (p : P) :
    L * ev X p = ev Y p * L := by
  induction p with
  | nil => simp [ev]
  | cons a as ih =>
    simp only [ev, mul_add, add_mul]
    rw [scalar_move a L, ← mul_assoc L X (ev X as), h, mul_assoc Y L,
      ih, ← mul_assoc Y (ev Y as)]

theorem ev_comm {X Y : R} (h : Y * X = X * Y) (p : P) :
    Y * ev X p = ev X p * Y :=
  ev_intertwine Y X X h p

theorem ev_self_comm (X : R) (p : P) : X * ev X p = ev X p * X :=
  ev_comm rfl p

theorem ev_pair_comm (X : R) (p q : P) :
    ev X p * ev X q = ev X q * ev X p :=
  ev_comm (ev_self_comm X p).symm q

theorem ev_add (X : R) (p q : P) : ev X (add p q) = ev X p + ev X q := by
  induction p generalizing q with
  | nil => simp [add, ev]
  | cons a as ih =>
    cases q with
    | nil => simp [add, ev]
    | cons b bs =>
      simp only [add, ev, ih, map_add, mul_add]
      abel

theorem ev_neg (X : R) (p : P) : ev X (neg p) = - ev X p := by
  induction p with
  | nil => simp [neg, ev]
  | cons a as ih =>
    change sc (-a) + X * ev X (neg as) = -(sc a + X * ev X as)
    simp [sc,ih] <;> abel

theorem ev_sub (X : R) (p q : P) : ev X (sub p q) = ev X p - ev X q := by
  rw [sub, ev_add, ev_neg, sub_eq_add_neg]

theorem ev_scale (X : R) (a : F) (p : P) :
    ev X (p.map (fun c => a * c)) = sc a * ev X p := by
  induction p with
  | nil => simp [ev]
  | cons c cs ih =>
    simp only [List.map_cons, ev, map_mul, ih, mul_add]
    rw [← mul_assoc X (sc a : R), scalar_move a X, mul_assoc]

theorem ev_mul (X : R) (p q : P) : ev X (mul p q) = ev X p * ev X q := by
  induction p with
  | nil => simp [mul, ev]
  | cons a as ih =>
    simp only [mul, ev_add, ev_scale, ev, ih, map_zero, zero_add]
    noncomm_ring

theorem ev_comp (X : R) (p q : P) : ev X (comp p q) = ev (ev X q) p := by
  induction p with
  | nil => rfl
  | cons a as ih =>
    simp only [comp, ev_add, ev_mul, ih, ev, mul_zero, add_zero]

theorem ev_normalize (X : R) (p : P) : ev X (norm p) = ev X p := by
  induction p with
  | nil => rfl
  | cons a as ih =>
    cases h : norm as with
    | nil =>
      rw [h] at ih
      by_cases ha : a = 0
      · simp [norm, h, ha, ev, ← ih]
      · simp [norm, h, ha, ev, ← ih]
    | cons b bs =>
      rw [h] at ih
      simpa [norm, h, ev] using congrArg (fun z => sc a + X*z) ih

theorem ev_eqP (X : R) {p q : P} (h : eqP p q = true) :
    ev X p = ev X q := by
  have hn : norm p = norm q := by simpa [eqP] using h
  rw [← ev_normalize X p, ← ev_normalize X q, hn]

theorem ev_negVarAux (X : R) (p : P) (b : Bool) :
    ev X (negVarAux b p) = if b then -ev (-X) p else ev (-X) p := by
  induction p generalizing b with
  | nil => cases b <;> simp [negVarAux, ev]
  | cons a as ih =>
    cases b <;> simp [sc,negVarAux, ev, ih, map_neg, neg_mul, mul_neg] <;> abel

theorem ev_negVar (X : R) (p : P) : ev X (negVar p) = ev (-X) p := by
  simpa [negVar] using ev_negVarAux X p false

theorem anticommuting_move (S Z : R) (h : Z*S = (-S)*Z) (p : P) :
    Z * ev S p = ev (-S) p * Z := by
  induction p with
  | nil => simp [ev]
  | cons a as ih =>
    simp only [ev, mul_add, add_mul]
    rw [scalar_move a Z, ← mul_assoc Z S, h, mul_assoc (-S) Z,
      ih, ← mul_assoc (-S) (ev (-S) as)]

def ep (S Z : R) (u : Pair) : R := ev S u.1 + ev S u.2 * Z

theorem ep_add (S Z : R) (u v : Pair) :
    ep S Z (pairAdd u v) = ep S Z u + ep S Z v := by
  simp only [ep, pairAdd, ev_add, add_mul]
  abel

theorem ev_square_relation (S : R) (d : F) :
    ev S [d, 0, 2] = sc d - S*S := by
  have h2 : (2:F) = -1 := by decide
  simp [ev, h2, sub_eq_add_neg] <;> noncomm_ring

theorem ep_mul (S Z : R) (d : F)
    (h : Z*S = (-S)*Z) (hz : Z*Z = sc d - S*S) (u v : Pair) :
    ep S Z (pairMul d u v) = ep S Z u * ep S Z v := by
  simp only [ep, pairMul, ev_add, ev_mul, ev_negVar, ev_square_relation]
  symm
  calc
    (ev S u.1 + ev S u.2*Z)*(ev S v.1 + ev S v.2*Z) =
        ev S u.1*ev S v.1 + (ev S u.1*ev S v.2)*Z +
        ev S u.2*(Z*ev S v.1) + ev S u.2*((Z*ev S v.2)*Z) := by
      noncomm_ring
    _ = ev S u.1*ev S v.1 + (ev S u.1*ev S v.2)*Z +
        ev S u.2*(ev (-S) v.1*Z) + ev S u.2*((ev (-S) v.2*Z)*Z) := by
      rw [anticommuting_move S Z h v.1, anticommuting_move S Z h v.2]
    _ = ev S u.1*ev S v.1 + ev S u.2*ev (-S) v.2*(Z*Z) +
          (ev S u.1*ev S v.2 + ev S u.2*ev (-S) v.1)*Z := by
      noncomm_ring
    _ = _ := by rw [hz]

theorem ep_comp (S Z : R) (d : F) (h : Z*S=(-S)*Z)
    (hz : Z*Z=sc d-S*S) (p : P) (b : Pair) :
    ep S Z (pairComp d p b) = ev (ep S Z b) p := by
  induction p with
  | nil => simp [pairComp, ep, ev]
  | cons a as ih =>
    rw [pairComp, ep_add, ep_mul S Z d h hz, ih]
    simp [ev, ep]

-- If both evaluated components are multiples of f, f(S)=0 suffices;
-- no completeness of the polynomial-pair rewriting system is presupposed.
theorem pair_certificate (S Z : R) (d : F) (h : Z*S=(-S)*Z)
    (hz : Z*Z=sc d-S*S) (p : P) (b : Pair) (f a c : P)
    (hf : ev S f = 0)
    (h0 : eqP (pairComp d p b).1 (mul f a) = true)
    (h1 : eqP (pairComp d p b).2 (mul f c) = true) :
    ev (ep S Z b) p = 0 := by
  rw [← ep_comp S Z d h hz]
  simp only [ep, ev_eqP S h0, ev_eqP S h1, ev_mul, hf, zero_mul, zero_add]

end P036F3PointwiseSound
