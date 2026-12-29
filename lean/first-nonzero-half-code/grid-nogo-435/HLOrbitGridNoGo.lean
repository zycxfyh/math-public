import HLOrbitGridAffine
import HLOrbitLimitOnto

/- Static candidate: combine the exact conditional common limit with a finite
   metric-grid obstruction. UNCOMPILED. No Covering import, no oracle. -/
namespace HLHalf.GridNoGo
open HLHalf.Round HLHalf.TupleLimit HLHalf.Sheets HLHalf.GridLift HLHalf.GridAffine
open HLHalf.Fiber HLHalf.Lattice HLHalf.LimitOnto
open Filter Set Topology

theorem no_positive_orbit_orthant (n : ℕ) (g : Vec (n+2) → Vec (n+2))
    (a b : ℝ) (ha : 0 < a) (hb : 0 ≤ b)
    (bounds : ∀ u v, a*signedL1 u v ≤ l1 (g u) (g v) ∧
      l1 (g u) (g v) ≤ b*signedL1 u v)
    (origin : g 0 = 0) (nonneg : ∀ u i, 0 ≤ g u i)
    (onto : ∀ y : Vec (n+2), (∀ i, 0 ≤ y i) → ∃ z, g z = y) :
    False := by
  let x := axes n 1 0
  have hx : l1 x 0 = 1 := by
    dsimp [x]
    rw [← axes_zero n,l1_axes]
    norm_num
  have normbounds (u : Vec (n+2)) :
      a*l1 u 0 ≤ l1 (g u) 0 ∧ l1 (g u) 0 ≤ b*l1 u 0 := by
    simpa [signedL1,origin] using bounds u 0
  have hxb := normbounds x
  rw [hx,mul_one,mul_one] at hxb
  have hab : a ≤ b := hxb.1.trans hxb.2
  have hb' : 0 < b := ha.trans_le hab
  let r := (a/b)/2
  have hr : 0 < r := by dsimp [r]; positivity
  have har : 0 < a*r := mul_pos ha hr
  -- One mesh count ensures both the input path and every target edge are short.
  obtain ⟨m,hm⟩ := exists_nat_gt (max (max (2/r) (2*b/(a*r))) (1:ℝ))
  have hm1 : (1:ℝ) < (m:ℝ) := (le_max_right _ _).trans_lt hm
  have hmR : 0 < (m:ℝ) := by linarith
  have hmN : 0 < m := by exact_mod_cast hmR
  have hmr : 2/r < (m:ℝ) :=
    ((le_max_left _ _).trans (le_max_left _ _)).trans_lt hm
  have hmar : 2*b/(a*r) < (m:ℝ) :=
    ((le_max_right _ _).trans (le_max_left _ _)).trans_lt hm
  have hshort : 2/(m:ℝ) < r := by
    apply (div_lt_iff₀ hmR).mpr
    have hh := (div_lt_iff₀ hr).mp hmr
    simpa [mul_comm] using hh
  have htarget : 2*b/(m:ℝ) < a*r := by
    apply (div_lt_iff₀ hmR).mpr
    have hh := (div_lt_iff₀ har).mp hmar
    simpa [mul_comm, mul_left_comm] using hh
  let p : ℕ → Vec (n+2) := axisPath n m
  let Y : ℕ → ℕ → Vec (n+2) := fun i j =>
    blend ((i:ℝ)/(m:ℝ)) (g (p j)) (g x)
  have hp0 : p 0 = x := axisPath_zero n m
  have hpEnd : p (2*m) = -x := by
    rw [show p (2*m) = -p 0 from axisPath_end n m hmN,hp0]
  have par (i : ℕ) (hi : i ≤ m) : 0 ≤ (i:ℝ)/(m:ℝ) ∧ (i:ℝ)/(m:ℝ) ≤ 1 := by
    constructor
    · positivity
    · apply (div_le_iff₀ hmR).mpr
      simpa using (show (i:ℝ) ≤ (m:ℝ) by exact_mod_cast hi)
  have pb (j : ℕ) (hj : j ≤ 2*m) : a ≤ l1 (g (p j)) 0 ∧ l1 (g (p j)) 0 ≤ b := by
    have hh := normbounds (p j)
    rw [show l1 (p j) 0 = 1 from axisPath_norm n m j hmN hj,mul_one,mul_one] at hh
    exact hh
  have hnon (i j : ℕ) (hi : i ≤ m) : ∀ t, 0 ≤ Y i j t :=
    blend_nonneg _ _ _ (par i hi).1 (par i hi).2 (nonneg _) (nonneg _)
  have ynorm (i j : ℕ) (hi : i ≤ m) (hj : j ≤ 2*m) :
      a ≤ l1 (Y i j) 0 ∧ l1 (Y i j) 0 ≤ b := by
    change a ≤ l1 (blend ((i:ℝ)/(m:ℝ)) (g (p j)) (g x)) 0 ∧
      l1 (blend ((i:ℝ)/(m:ℝ)) (g (p j)) (g x)) 0 ≤ b
    rw [blend_norm _ _ _ (par i hi).1 (par i hi).2 (nonneg _) (nonneg _)]
    have h0 := (par i hi).1
    have h1 := sub_nonneg.mpr (par i hi).2
    constructor
    · have hl := mul_le_mul_of_nonneg_left (pb j hj).1 h1
      have hr' := mul_le_mul_of_nonneg_left hxb.1 h0
      nlinarith
    · have hl := mul_le_mul_of_nonneg_left (pb j hj).2 h1
      have hr' := mul_le_mul_of_nonneg_left hxb.2 h0
      nlinarith
  have hsep (i j : ℕ) (hi : i ≤ m) (hj : j ≤ 2*m) (u : Vec (n+2))
      (hu : g u = Y i j) : 4*r ≤ l1 u (-u) := by
    have hh := (normbounds u).2
    rw [hu] at hh
    have hlow : a ≤ b*l1 u 0 := (ynorm i j hi hj).1.trans hh
    have hh' : a/b ≤ l1 u 0 := (div_le_iff₀ hb').mpr (by simpa [mul_comm] using hlow)
    rw [self_neg_l1]
    dsimp [r]
    linarith
  have hleft (i : ℕ) : Y i 0 = g x := by
    dsimp [Y]
    rw [hp0,blend_same]
  have hright (i : ℕ) : Y i (2*m) = g x := by
    dsimp [Y]
    rw [hpEnd,map_neg g a b ha bounds x,blend_same]
  have htop (j : ℕ) : Y m j = g x := by
    dsimp [Y]
    rw [div_self (ne_of_gt hmR),blend_one]
  have hhor (i j : ℕ) (hi : i ≤ m) (hj : j < 2*m) :
      l1 (Y i j) (Y i (j+1)) < a*r := by
    change l1 (blend ((i:ℝ)/(m:ℝ)) (g (p j)) (g x))
      (blend ((i:ℝ)/(m:ℝ)) (g (p (j+1))) (g x)) < a*r
    rw [blend_horiz _ _ _ _ (par i hi).2]
    have hd := axisPath_step n m j hmN
    have hsg : signedL1 (p j) (p (j+1)) ≤ 2/(m:ℝ) := (min_le_left _ _).trans hd
    have hg := (bounds (p j) (p (j+1))).2.trans (mul_le_mul_of_nonneg_left hsg hb)
    have h0 := (par i hi).1
    have h1 := sub_nonneg.mpr (par i hi).2
    calc
      (1-(i:ℝ)/(m:ℝ))*l1 (g (p j)) (g (p (j+1)))
          ≤ (1-(i:ℝ)/(m:ℝ))*(b*(2/(m:ℝ))) := mul_le_mul_of_nonneg_left hg h1
      _ ≤ 1*(b*(2/(m:ℝ))) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = 2*b/(m:ℝ) := by ring
      _ < a*r := htarget
  have hver (i j : ℕ) (hi : i < m) (hj : j ≤ 2*m) :
      l1 (Y i j) (Y (i+1) j) < a*r := by
    change l1 (blend ((i:ℝ)/(m:ℝ)) (g (p j)) (g x))
      (blend (((i+1:ℕ):ℝ)/(m:ℝ)) (g (p j)) (g x)) < a*r
    rw [blend_vert]
    have hcast : ((i+1:ℕ):ℝ)/(m:ℝ) = (i:ℝ)/(m:ℝ)+1/(m:ℝ) := by
      rw [Nat.cast_succ,add_div]
    rw [hcast,show (i:ℝ)/(m:ℝ)-((i:ℝ)/(m:ℝ)+1/(m:ℝ))= -(1/(m:ℝ)) by ring,
        abs_neg,abs_of_nonneg (by positivity)]
    have ht := l1_triangle (g x) 0 (g (p j))
    rw [l1_comm 0 (g (p j))] at ht
    have hd : l1 (g x) (g (p j)) ≤ 2*b := by linarith [hxb.2,(pb j hj).2]
    calc
      (1/(m:ℝ))*l1 (g x) (g (p j)) ≤ (1/(m:ℝ))*(2*b) :=
        mul_le_mul_of_nonneg_left hd (by positivity)
      _ = 2*b/(m:ℝ) := by ring
      _ < a*r := htarget
  exact finite_grid_obstruction g a b r m (2*m) Y x ha bounds onto
    (fun i j hi _ => hnon i j hi) hsep (fun i _ => hleft i) hhor hr hver
    (fun i _ => hright i) (fun j _ => htop j) p hp0
    (fun j _ => by dsimp [Y]; simp [blend_zero])
    (fun j _ => (axisPath_step n m j hmN).trans_lt hshort)
    (by
      intro he
      have h : p (2*m) = p 0 := he.trans hp0.symm
      exact axisPath_end_ne n m hmN h)

-- The conditional adapter is useful independently of establishing a canonical mesh.
theorem no_two_sided_coding_with_mesh (n : ℕ) (c : Coding (n+2))
    (h : ℕ → ℝ) (a b H : ℝ)
    (hh : ∀ j, 0 < h j) (hH : ∀ j, h j ≤ H) (h0 : Tendsto h atTop (𝓝 0))
    (ha : 0 < a) (hb : 0 ≤ b)
    (lo : ∀ u v : Fin (n+2) → Int, a*signedL1 (intReal u) (intReal v) ≤
      l1 (natReal (vectorCode c u)) (natReal (vectorCode c v)))
    (hi : ∀ u v : Fin (n+2) → Int, l1 (natReal (vectorCode c u)) (natReal (vectorCode c v)) ≤
      b*signedL1 (intReal u) (intReal v)) : False := by
  obtain ⟨U,hU,g,hg,horigin,hnon,hbounds,honto⟩ :=
    common_rounded_limit_onto c h a b H hh hH h0 ha hb lo hi
  exact no_positive_orbit_orthant n g a b ha hb hbounds horigin hnon honto

end HLHalf.GridNoGo
