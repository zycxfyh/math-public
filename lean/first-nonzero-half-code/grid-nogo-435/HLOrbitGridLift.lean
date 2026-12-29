import HLOrbitSheets

/- Static candidate: a finite metric grid with a nontrivial lifted bottom row
   and constant remaining boundary cannot exist. No covering-lift import.
   UNCOMPILED; depends only on the already qualified sheet lemmas. -/
namespace HLHalf.GridLift
open HLHalf.Round HLHalf.TupleLimit HLHalf.Sheets

variable {n : ℕ}

noncomputable def edgeLift (g : Vec n → Vec n) (r : ℝ) (u y : Vec n) :
    Vec n := by
  classical
  exact if h : ∃ z : Vec n, g z = y ∧ l1 u z < r then Classical.choose h else u

theorem edgeLift_spec (g : Vec n → Vec n) (a b r : ℝ) (ha : 0 < a)
    (bounds : ∀ x y, a * signedL1 x y ≤ l1 (g x) (g y) ∧
      l1 (g x) (g y) ≤ b * signedL1 x y)
    (onto : ∀ y : Vec n, (∀ i, 0 ≤ y i) → ∃ z, g z = y)
    (u y : Vec n) (hsep : 4*r ≤ l1 u (-u))
    (hy : ∀ i, 0 ≤ y i) (hnear : l1 (g u) y < a*r) :
    g (edgeLift g r u y) = y ∧ l1 u (edgeLift g r u y) < r := by
  classical
  have h := (nearby_unique_sheet g a b ha bounds onto u y r hsep hy hnear).exists
  unfold edgeLift
  rw [dif_pos h]
  exact Classical.choose_spec h

theorem same_fiber_close (g : Vec n → Vec n) (a b r : ℝ) (ha : 0 < a)
    (bounds : ∀ x y, a * signedL1 x y ≤ l1 (g x) (g y) ∧
      l1 (g x) (g y) ≤ b * signedL1 x y)
    (u v : Vec n) (he : g u = g v)
    (hsep : 4*r ≤ l1 u (-u)) (hclose : l1 u v < 4*r) : u = v := by
  rcases (map_eq_iff_orbit g a b ha bounds u v).mp he with h|h
  · exact h
  · have hv : v = -u := by simpa using (congrArg Neg.neg h).symm
    rw [hv] at hclose
    exact (not_lt_of_ge hsep hclose).elim

noncomputable def rowLift (g : Vec n → Vec n) (r : ℝ) (Y : ℕ → ℕ → Vec n)
    (x : Vec n) (i : ℕ) : ℕ → Vec n
  | 0 => x
  | j+1 => edgeLift g r (rowLift g r Y x i j) (Y i (j+1))

section Grid
variable (g : Vec n → Vec n) (a b r : ℝ) (m k : ℕ)
    (Y : ℕ → ℕ → Vec n) (x : Vec n)
variable (ha : 0 < a)
    (bounds : ∀ u v, a * signedL1 u v ≤ l1 (g u) (g v) ∧
      l1 (g u) (g v) ≤ b * signedL1 u v)
    (onto : ∀ y : Vec n, (∀ t, 0 ≤ y t) → ∃ z, g z = y)
    (hnon : ∀ i j, i ≤ m → j ≤ k → ∀ t, 0 ≤ Y i j t)
    (hsep : ∀ i j, i ≤ m → j ≤ k → ∀ u, g u = Y i j → 4*r ≤ l1 u (-u))
    (hleft : ∀ i, i ≤ m → Y i 0 = g x)
    (hhor : ∀ i j, i ≤ m → j < k → l1 (Y i j) (Y i (j+1)) < a*r)

include ha bounds onto hnon hsep hleft hhor

theorem rowLift_hit (i : ℕ) (hi : i ≤ m) :
    ∀ j, j ≤ k → g (rowLift g r Y x i j) = Y i j := by
  intro j
  induction j with
  | zero => intro _; simpa [rowLift] using (hleft i hi).symm
  | succ j ih =>
    intro hj
    have hj' : j < k := by omega
    have hc := ih (by omega)
    have hnear : l1 (g (rowLift g r Y x i j)) (Y i (j+1)) < a*r := by
      rw [hc]
      exact hhor i j hi hj'
    exact (edgeLift_spec g a b r ha bounds onto _ _
      (hsep i j hi (by omega) _ hc) (hnon i (j+1) hi hj) hnear).1

theorem rowLift_step (i j : ℕ) (hi : i ≤ m) (hj : j < k) :
    l1 (rowLift g r Y x i j) (rowLift g r Y x i (j+1)) < r := by
  have hc := rowLift_hit g a b r m k Y x ha bounds onto hnon hsep hleft hhor i hi j (by omega)
  have hn : l1 (g (rowLift g r Y x i j)) (Y i (j+1)) < a*r := by
    rw [hc]
    exact hhor i j hi hj
  exact (edgeLift_spec g a b r ha bounds onto _ _
    (hsep i j hi (by omega) _ hc) (hnon i (j+1) hi (by omega)) hn).2

theorem finite_grid_obstruction
    (hr : 0 < r)
    (hver : ∀ i j, i < m → j ≤ k → l1 (Y i j) (Y (i+1) j) < a*r)
    (hright : ∀ i, i ≤ m → Y i k = g x)
    (htop : ∀ j, j ≤ k → Y m j = g x)
    (p : ℕ → Vec n)
    (hp0 : p 0 = x)
    (hpY : ∀ j, j ≤ k → g (p j) = Y 0 j)
    (hpstep : ∀ j, j < k → l1 (p j) (p (j+1)) < r)
    (hpbad : p k ≠ x) : False := by
  let L := rowLift g r Y x
  have hit (i j : ℕ) (hi : i ≤ m) (hj : j ≤ k) : g (L i j) = Y i j :=
    rowLift_hit g a b r m k Y x ha bounds onto hnon hsep hleft hhor i hi j hj
  have step (i j : ℕ) (hi : i ≤ m) (hj : j < k) : l1 (L i j) (L i (j+1)) < r :=
    rowLift_step g a b r m k Y x ha bounds onto hnon hsep hleft hhor i j hi hj
  have same (i j : ℕ) (hi : i ≤ m) (hj : j ≤ k) (v : Vec n)
      (hv : g v = Y i j) (hc : l1 (L i j) v < 4*r) : L i j = v :=
    same_fiber_close g a b r ha bounds _ _ ((hit i j hi hj).trans hv.symm)
      (hsep i j hi hj _ (hit i j hi hj)) hc
  -- Each square commutes: the two lifted paths around it cannot differ by sign.
  have vclose (i : ℕ) (hi : i < m) : ∀ j, j ≤ k → l1 (L i j) (L (i+1) j) < r := by
    intro j
    induction j with
    | zero =>
      intro _
      change l1 x x < r
      rwa [(l1_eq_zero_iff x x).mpr rfl]
    | succ j ih =>
      intro hj
      have hj' : j < k := by omega
      have hi' : i+1 ≤ m := by omega
      have hv : l1 (L i j) (L (i+1) j) < r := ih (by omega)
      have hu : l1 (L i j) (L i (j+1)) < r := step i j (by omega) hj'
      have hv' : l1 (L (i+1) j) (L (i+1) (j+1)) < r := step (i+1) j hi' hj'
      let w := edgeLift g r (L i (j+1)) (Y (i+1) (j+1))
      have hnear : l1 (g (L i (j+1))) (Y (i+1) (j+1)) < a*r := by
        rw [hit i (j+1) (by omega) hj]
        exact hver i (j+1) hi hj
      have hw : g w = Y (i+1) (j+1) ∧ l1 (L i (j+1)) w < r :=
        edgeLift_spec g a b r ha bounds onto _ _
          (hsep i (j+1) (by omega) hj _ (hit i (j+1) (by omega) hj))
          (hnon (i+1) (j+1) hi' hj) hnear
      have h1 := l1_triangle (L (i+1) (j+1)) (L (i+1) j) w
      have h2 := l1_triangle (L (i+1) j) (L i j) w
      have h3 := l1_triangle (L i j) (L i (j+1)) w
      rw [l1_comm (L (i+1) (j+1)) (L (i+1) j)] at h1
      rw [l1_comm (L (i+1) j) (L i j)] at h2
      have hc : l1 (L (i+1) (j+1)) w < 4*r := by linarith [hw.2]
      have he := same (i+1) (j+1) hi' hj w hw.1 hc
      rw [he]
      exact hw.2
  -- Right boundary constant: short vertical lifts cannot exchange rows.
  have right_eq (i : ℕ) (hi : i < m) : L i k = L (i+1) k := by
    apply same i k (by omega) le_rfl
    · rw [hit (i+1) k (by omega) le_rfl,hright (i+1) (by omega),hright i (by omega)]
    · linarith [vclose i hi k le_rfl]
  have right_all : ∀ i, i ≤ m → L 0 k = L i k := by
    intro i
    induction i with
    | zero => intro _; rfl
    | succ i ih =>
      intro hi
      exact (ih (by omega)).trans (right_eq i (by omega))
  -- Top row is the constant lift from x.
  have top_all : ∀ j, j ≤ k → L m j = x := by
    intro j
    induction j with
    | zero => intro _; rfl
    | succ j ih =>
      intro hj
      have hc := step m j le_rfl (by omega)
      rw [ih (by omega), l1_comm x (L m (j+1))] at hc
      apply same m (j+1) le_rfl hj x
      · exact (htop (j+1) hj).symm
      · linarith
  -- The given bottom row is the lift because adjacent points are close.
  have bottom_all : ∀ j, j ≤ k → L 0 j = p j := by
    intro j
    induction j with
    | zero => intro _; exact hp0.symm
    | succ j ih =>
      intro hj
      have hs := step 0 j (by omega) (by omega)
      rw [ih (by omega)] at hs
      have ht := l1_triangle (L 0 (j+1)) (p j) (p (j+1))
      rw [l1_comm (L 0 (j+1)) (p j)] at ht
      apply same 0 (j+1) (by omega) hj (p (j+1)) (hpY (j+1) hj)
      linarith [hpstep j (by omega)]
  exact hpbad ((bottom_all k le_rfl).symm.trans ((right_all m le_rfl).trans (top_all k le_rfl)))
end Grid
end HLHalf.GridLift
