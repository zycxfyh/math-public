import HLOrbitTupleLimit
import HLOrbitCommonLimit

/- Candidate, not checked. Shared rounded-map limits and bounds only;
   surjectivity of the limit and covering obstruction are separate. -/
open Filter Set Topology
namespace HLHalf.LimitBounds
open HLHalf.Fiber HLHalf.Round HLHalf.Lattice HLHalf.Scaled HLHalf.Preimage
open HLHalf.TupleLimit HLHalf.CommonLimit

theorem rounded_family_compact (c : Coding n) (h : ℕ → ℝ) (a b H : ℝ)
    (hh : ∀ j, 0 < h j) (hH : ∀ j, h j ≤ H) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (lo : ∀ u v : Fin n → Int, a * signedL1 (intReal u) (intReal v) ≤
      l1 (natReal (vectorCode c u)) (natReal (vectorCode c v)))
    (hi : ∀ u v : Fin n → Int, l1 (natReal (vectorCode c u)) (natReal (vectorCode c v)) ≤
      b * signedL1 (intReal u) (intReal v))
    (x : Vec n) :
    ∃ K : Set (Vec n), IsCompact K ∧ ∀ j, roundedCode c (h j) x ∈ K := by
  let w := natReal (vectorCode c 0)
  apply size_bounded_compact (fun j => roundedCode c (h j) x)
    (b * (size x + 2*(n:ℝ)*H) + H*size w)
  intro j
  have hdist := (roundedCode_bounds c (h j) a b (hh j) ha hb lo hi x 0).2
  rw [signed_zero,roundedCode_zero] at hdist
  have ht := l1_triangle (roundedCode c (h j) x) (scale (h j) w) 0
  change size (roundedCode c (h j) x) ≤
    l1 (roundedCode c (h j) x) (scale (h j) w) + size (scale (h j) w) at ht
  rw [size_scale _ (hh j).le] at ht
  have he : 2*(n:ℝ)*h j ≤ 2*(n:ℝ)*H :=
    mul_le_mul_of_nonneg_left (hH j) (by positivity)
  have hb' : b*(size x+2*(n:ℝ)*h j) ≤ b*(size x+2*(n:ℝ)*H) :=
    mul_le_mul_of_nonneg_left (by linarith) hb
  have hw := mul_le_mul_of_nonneg_right (hH j) (size_nonneg w)
  change l1 (roundedCode c (h j) x) (scale (h j) w) ≤
    b*(size x+2*(n:ℝ)*h j) at hdist
  linarith

theorem limit_origin {I : Type*} {L : Filter I} [NeBot L] (c : Coding n)
    (h : I → ℝ) (hh : Tendsto h L (𝓝 0)) {g : Vec n}
    (hg : Tendsto (fun j => roundedCode c (h j) 0) L (𝓝 g)) : g = 0 := by
  have h0 : Tendsto (fun j => roundedCode c (h j) 0) L (𝓝 (0 : Vec n)) := by
    apply tendsto_pi_nhds.mpr
    intro i
    simp only [roundedCode_zero,scale,Pi.zero_apply]
    have hc : Tendsto (fun _ : I => natReal (vectorCode c 0) i) L
        (𝓝 (natReal (vectorCode c 0) i)) := tendsto_const_nhds
    simpa using hh.mul hc
  exact tendsto_nhds_unique hg h0

theorem rounded_limit_bounds {I : Type*} {L : Filter I} [NeBot L]
    (c : Coding n) (h : I → ℝ) (a b : ℝ)
    (hh : ∀ j, 0 < h j) (h0 : Tendsto h L (𝓝 0)) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (lo : ∀ u v : Fin n → Int, a * signedL1 (intReal u) (intReal v) ≤
      l1 (natReal (vectorCode c u)) (natReal (vectorCode c v)))
    (hi : ∀ u v : Fin n → Int, l1 (natReal (vectorCode c u)) (natReal (vectorCode c v)) ≤
      b * signedL1 (intReal u) (intReal v))
    (g : Vec n → Vec n) (hg : ∀ x, Tendsto (fun j => roundedCode c (h j) x) L (𝓝 (g x)))
    (x y : Vec n) :
    a * signedL1 x y ≤ l1 (g x) (g y) ∧ l1 (g x) (g y) ≤ b * signedL1 x y := by
  have hdist := tendsto_l1 (hg x) (hg y)
  have hc (r : ℝ) : Tendsto (fun _ : I => r) L (𝓝 r) := tendsto_const_nhds
  have he : Tendsto (fun j => 2*(n:ℝ)*h j) L (𝓝 0) := by
    simpa using (hc (2*(n:ℝ))).mul h0
  have hl : Tendsto (fun j => a*(signedL1 x y-2*(n:ℝ)*h j))
      L (𝓝 (a*signedL1 x y)) := by
    simpa using (hc a).mul ((hc (signedL1 x y)).sub he)
  have hu : Tendsto (fun j => b*(signedL1 x y+2*(n:ℝ)*h j))
      L (𝓝 (b*signedL1 x y)) := by
    simpa using (hc b).mul ((hc (signedL1 x y)).add he)
  exact ⟨le_of_tendsto_of_tendsto' hl hdist
    (fun j => (roundedCode_bounds c (h j) a b (hh j) ha hb lo hi x y).1),
    le_of_tendsto_of_tendsto' hdist hu
    (fun j => (roundedCode_bounds c (h j) a b (hh j) ha hb lo hi x y).2)⟩

theorem common_rounded_limit (c : Coding n) (h : ℕ → ℝ) (a b H : ℝ)
    (hh : ∀ j, 0 < h j) (hH : ∀ j, h j ≤ H) (h0 : Tendsto h atTop (𝓝 0))
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (lo : ∀ u v : Fin n → Int, a * signedL1 (intReal u) (intReal v) ≤
      l1 (natReal (vectorCode c u)) (natReal (vectorCode c v)))
    (hi : ∀ u v : Fin n → Int, l1 (natReal (vectorCode c u)) (natReal (vectorCode c v)) ≤
      b * signedL1 (intReal u) (intReal v)) :
    ∃ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ atTop ∧
      ∃ g : Vec n → Vec n,
        (∀ x, Tendsto (fun j => roundedCode c (h j) x) (U : Filter ℕ) (𝓝 (g x))) ∧
        g 0 = 0 ∧ (∀ x i, 0 ≤ g x i) ∧
        (∀ x y, a * signedL1 x y ≤ l1 (g x) (g y) ∧ l1 (g x) (g y) ≤ b * signedL1 x y) := by
  obtain ⟨U,hU,g,hg⟩ := common_atTop_limit (fun j x => roundedCode c (h j) x)
    (rounded_family_compact c h a b H hh hH ha hb lo hi)
  have hm : Tendsto h (U : Filter ℕ) (𝓝 0) := h0.mono_left hU
  refine ⟨U,hU,g,hg,limit_origin c h hm (hg 0),?_ ,?_⟩
  · intro x
    exact limit_nonneg (hg x) (fun j => roundedCode_nonneg c (h j) (hh j).le x)
  · exact rounded_limit_bounds c h a b hh hm ha hb lo hi g hg

#print axioms rounded_family_compact
#print axioms limit_origin
#print axioms rounded_limit_bounds
#print axioms common_rounded_limit
end HLHalf.LimitBounds

