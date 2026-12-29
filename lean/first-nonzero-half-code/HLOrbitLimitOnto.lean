import HLOrbitLimitBounds

/- Candidate, not checked. Surjectivity of the SAME common-U limit.
   No covering-space obstruction, and no general nonexistence here. -/
open Filter Set Topology
namespace HLHalf.LimitOnto
open HLHalf.Fiber HLHalf.Round HLHalf.Lattice HLHalf.Scaled HLHalf.Preimage
open HLHalf.TupleLimit HLHalf.CommonLimit HLHalf.LimitBounds

theorem common_limit_hits_target (c : Coding n) (h : ℕ → ℝ) (a b H : ℝ)
    (hh : ∀ j, 0 < h j) (hH : ∀ j, h j ≤ H) (h0 : Tendsto h atTop (𝓝 0))
    (ha : 0 < a) (hb : 0 ≤ b)
    (lo : ∀ u v : Fin n → Int, a * signedL1 (intReal u) (intReal v) ≤
      l1 (natReal (vectorCode c u)) (natReal (vectorCode c v)))
    (hi : ∀ u v : Fin n → Int, l1 (natReal (vectorCode c u)) (natReal (vectorCode c v)) ≤
      b * signedL1 (intReal u) (intReal v))
    (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop)
    (g : Vec n → Vec n) (hg : ∀ x, Tendsto (fun j => roundedCode c (h j) x)
      (U : Filter ℕ) (𝓝 (g x)))
    (y : Vec n) (hy : ∀ i, 0 ≤ y i) :
    ∃ x, g x = y := by
  classical
  -- The chosen source x_j is a genuine mesh representative for every j.
  choose z hz he hs using fun j => approximate_onto_bounded c (h j) a (hh j) lo y hy
  let p : ℕ → Vec n := fun j => scale (h j) (intReal (z j))
  let w := natReal (vectorCode c 0)
  have hsize : ∀ j, size (p j) ≤ (size y + H*size w)/a := by
    intro j
    have hs' : a * size (p j) ≤ size y + h j * size w := hs j
    have hw := mul_le_mul_of_nonneg_right (hH j) (size_nonneg w)
    apply (le_div_iff₀ ha).mpr
    linarith
  have hcomp := size_bounded_compact p _ hsize
  -- Same U as for the pointwise rounded map, never a new filter.
  obtain ⟨q,hq⟩ := common_limit U (fun j (_ : Unit) => p j) (fun _ => hcomp)
  let x := q ()
  have hp : Tendsto p (U : Filter ℕ) (𝓝 x) := hq ()
  have hm : Tendsto h (U : Filter ℕ) (𝓝 0) := h0.mono_left hU
  have htri : ∀ j, l1 (roundedCode c (h j) x) y ≤
      b * (l1 x (p j) + 2*(n:ℝ)*h j) + (n:ℝ)*h j := by
    intro j
    have ht := l1_triangle (roundedCode c (h j) x) (roundedCode c (h j) (p j)) y
    have hu := (roundedCode_bounds c (h j) a b (hh j) ha.le hb lo hi x (p j)).2
    have hmin : signedL1 x (p j) ≤ l1 x (p j) := min_le_left _ _
    have hle : b*(signedL1 x (p j)+2*(n:ℝ)*h j) ≤
        b*(l1 x (p j)+2*(n:ℝ)*h j) :=
      mul_le_mul_of_nonneg_left (by linarith) hb
    have herror : l1 (roundedCode c (h j) (p j)) y ≤ (n:ℝ)*h j := he j
    linarith
  have hc (r : ℝ) : Tendsto (fun _ : ℕ => r) (U : Filter ℕ) (𝓝 r) := tendsto_const_nhds
  have hconst (v : Vec n) : Tendsto (fun _ : ℕ => v) (U : Filter ℕ) (𝓝 v) :=
    tendsto_const_nhds
  have hp0 : Tendsto (fun j => l1 x (p j)) (U : Filter ℕ) (𝓝 0) := by
    rw [← (l1_eq_zero_iff x x).mpr rfl]
    exact tendsto_l1 (hconst x) hp
  have hright : Tendsto (fun j => b*(l1 x (p j)+2*(n:ℝ)*h j)+(n:ℝ)*h j)
      (U : Filter ℕ) (𝓝 0) := by
    simpa using ((hc b).mul (hp0.add ((hc (2*(n:ℝ))).mul hm))).add ((hc (n:ℝ)).mul hm)
  have hleft := tendsto_l1 (hg x) (hconst y)
  have hzero : l1 (g x) y ≤ 0 := le_of_tendsto_of_tendsto' hleft hright htri
  exact ⟨x,(l1_eq_zero_iff _ _).mp (le_antisymm hzero (l1_nonneg _ _))⟩

theorem common_rounded_limit_onto (c : Coding n) (h : ℕ → ℝ) (a b H : ℝ)
    (hh : ∀ j, 0 < h j) (hH : ∀ j, h j ≤ H) (h0 : Tendsto h atTop (𝓝 0))
    (ha : 0 < a) (hb : 0 ≤ b)
    (lo : ∀ u v : Fin n → Int, a * signedL1 (intReal u) (intReal v) ≤
      l1 (natReal (vectorCode c u)) (natReal (vectorCode c v)))
    (hi : ∀ u v : Fin n → Int, l1 (natReal (vectorCode c u)) (natReal (vectorCode c v)) ≤
      b * signedL1 (intReal u) (intReal v)) :
    ∃ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ atTop ∧
      ∃ g : Vec n → Vec n,
        (∀ x, Tendsto (fun j => roundedCode c (h j) x) (U : Filter ℕ) (𝓝 (g x))) ∧
        g 0 = 0 ∧ (∀ x i, 0 ≤ g x i) ∧
        (∀ x y, a * signedL1 x y ≤ l1 (g x) (g y) ∧ l1 (g x) (g y) ≤ b * signedL1 x y) ∧
        (∀ y : Vec n, (∀ i, 0 ≤ y i) → ∃ x, g x = y) := by
  obtain ⟨U,hU,g,hg,horigin,hnonneg,hbounds⟩ :=
    common_rounded_limit c h a b H hh hH h0 ha.le hb lo hi
  refine ⟨U,hU,g,hg,horigin,hnonneg,hbounds,?_⟩
  exact common_limit_hits_target c h a b H hh hH h0 ha hb lo hi U hU g hg

#print axioms common_limit_hits_target
#print axioms common_rounded_limit_onto
end HLHalf.LimitOnto
