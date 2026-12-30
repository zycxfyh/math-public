import P105UnitizationOrder

/-! Candidate, uncompiled. The original AOU cone is explicitly represented,
with actual arbitrary directed nets, no sequential-for-net substitution. -/
open Filter
open scoped Topology
namespace P105

variable {E : Type*} [NormedAddCommGroup E] [Lattice E]
    [HasSolidNorm E] [IsOrderedAddMonoid E] [CompleteSpace E]

def UAntitone {ι : Type*} [Preorder ι] (z : ι → E × ℝ) : Prop :=
  ∀ i j,i≤j → uLe (z j) (z i)

def UBounded {ι : Type*} (z : ι → E × ℝ) : Prop :=
  ∃ l u, ∀ i,uLe l (z i) ∧ uLe (z i) u

def UInf {ι : Type*} (z : ι → E × ℝ) (w : E × ℝ) : Prop :=
  (∀ i,uLe w (z i)) ∧ (∀ q,(∀ i,uLe q (z i))→uLe q w)

section Net
variable {ι : Type*} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]

theorem regular_antitone (hKB : KB E) (z : ι → E × ℝ)
    (ha : UAntitone z) (hb : UBounded z) :
    ∃ w : E × ℝ,Tendsto z atTop (𝓝 w) := by
  obtain ⟨l,u,hu⟩ := hb
  let x : ι → E := fun i => (z i).1
  let a : ι → ℝ := fun i => (z i).2-l.2
  have hn : ∀ i,0≤a i := fun i => sub_nonneg.mpr (scalar_mono (hu i).1)
  have hx := first_bounded z l u hu
  have hstep : ∀ i j,i≤j→‖posPart (x j-x i)‖≤a i-a j := by
    intro i j hij
    have hh := ha i j hij
    unfold uLe at hh
    have he : posPart (x j-x i)=negPart ((z i).1-(z j).1) := by
      simp [x,posPart_def,negPart_def,neg_sub]
    rw [he]
    dsimp [a]
    linarith
  obtain ⟨v,hv⟩ := almost_antitone_net hKB x a hn hx hstep
  have hmono : Antitone (fun i => (z i).2) := fun i j hij => scalar_mono (ha i j hij)
  have hlow : BddBelow (Set.range (fun i => (z i).2)) := ⟨l.2,by
    rintro _ ⟨i,rfl⟩
    exact scalar_mono (hu i).1⟩
  let c : ℝ := sInf (Set.range (fun i => (z i).2))
  have hc : Tendsto (fun i => (z i).2) atTop (𝓝 c) :=
    tendsto_atTop_isGLB hmono (isGLB_csInf (Set.range_nonempty _) hlow)
  refine ⟨(v,c),?_⟩
  simpa [x] using hv.prodMk_nhds hc

/-- The limit of a decreasing convergent net is its infimum in the
unitization order, because both one-sided sections of that order are closed. -/
theorem limit_is_inf (z : ι → E × ℝ) (ha : UAntitone z) (w : E × ℝ)
    (ht : Tendsto z atTop (𝓝 w)) : UInf z w := by
  constructor
  · intro i
    exact (closed_upper (z i)).mem_of_tendsto ht (by
      filter_upwards [eventually_ge_atTop i] with j hj
      exact ha i j hj)
  · intro q hq
    exact (closed_lower q).mem_of_tendsto ht (Eventually.of_forall hq)

/-- Bounded below suffices: restrict to a cofinal directed tail bounded above
by its first element. This keeps the original directed preorder. -/
theorem regular_antitone_lower (hKB : KB E) (z : ι → E × ℝ)
    (ha : UAntitone z) (l : E × ℝ) (hl : ∀ i,uLe l (z i)) :
    ∃ w : E × ℝ,Tendsto z atTop (𝓝 w) := by
  let i₀ : ι := Classical.choice inferInstance
  let J := {i : ι // i₀ ≤ i}
  letI : Nonempty J := ⟨⟨i₀,le_rfl⟩⟩
  letI : IsDirectedOrder J := ⟨by
    intro a b
    obtain ⟨c,hac,hbc⟩ := exists_ge_ge a.val b.val
    exact ⟨⟨c,a.property.trans hac⟩,hac,hbc⟩⟩
  let f : J → E × ℝ := fun i => z i.val
  have hfa : UAntitone f := fun i j hij => ha i.val j.val hij
  have hfb : UBounded f := ⟨l,z i₀,fun i => ⟨hl i.val,ha i₀ i.val i.property⟩⟩
  obtain ⟨w,hw⟩ := regular_antitone hKB f hfa hfb
  refine ⟨w,Filter.tendsto_atTop'.mpr ?_⟩
  intro s hs
  obtain ⟨N,hN⟩ := Filter.tendsto_atTop'.mp hw s hs
  exact ⟨N.val,fun j hj => hN ⟨j,N.property.trans hj⟩ hj⟩

/-- The standard regular/Levi property: every increasing net bounded above
in the unitization order converges. -/
theorem regular_monotone_upper (hKB : KB E) (z : ι → E × ℝ)
    (hm : ∀ i j,i≤j→uLe (z i) (z j)) (u : E × ℝ) (hu : ∀ i,uLe (z i) u) :
    ∃ w : E × ℝ,Tendsto z atTop (𝓝 w) := by
  let f : ι → E × ℝ := fun i => -z i
  have ha : UAntitone f := fun i j hij => (neg_contravariant (z j) (z i)).mpr (hm i j hij)
  have hl : ∀ i,uLe (-u) (f i) := fun i => (neg_contravariant u (z i)).mpr (hu i)
  obtain ⟨w,hw⟩ := regular_antitone_lower hKB f ha (-u) hl
  exact ⟨-w,by simpa [f] using hw.neg⟩

theorem order_continuous (hKB : KB E) (z : ι → E × ℝ)
    (ha : UAntitone z) (hi : UInf z (0,0)) :
    Tendsto (fun i => gauge (z i)) atTop (𝓝 0) := by
  obtain ⟨w,hw⟩ := regular_antitone_lower hKB z ha (0,0) hi.1
  have hfi := limit_is_inf z ha w hw
  have hw0 : w=(0,0) := uLe_antisymm (hi.2 w hfi.1) (hfi.2 (0,0) hi.1)
  have ht : Tendsto z atTop (𝓝 ((0 : E),(0 : ℝ))) := hw0 ▸ hw
  simpa only [gauge_zero, Function.comp_def] using (continuous_gauge.tendsto ((0 : E),(0 : ℝ))).comp ht

end Net
/-- The converse uses only the unitization's regularity for sequences.
A norm-bounded positive increasing sequence embeds as a bounded
decreasing net with zero scalar coordinate. -/
theorem KB_of_regular_seq
    (hreg : ∀ z : ℕ → E × ℝ,UAntitone z → UBounded z →
        ∃ w,Tendsto z atTop (𝓝 w)) : KB E := by
  intro x hx hpos hbounded
  obtain ⟨B,hB⟩ := hbounded
  let z : ℕ → E × ℝ := fun n => (-x n,0)
  have hza : UAntitone z := by
    intro i j hij
    unfold uLe z
    have hnon : 0≤x j-x i := sub_nonneg.mpr (hx hij)
    have he : -x i-(-x j)=x j-x i := by abel
    rw [he,negPart_eq_zero.mpr hnon,norm_zero,sub_self]
  have hzb : UBounded z := ⟨(0,-B),(0,0),by
    intro i
    unfold uLe z
    constructor
    · simpa [negPart_def,sup_eq_left.mpr (hpos i)] using hB i
    · have he : (0 : E)-(-x i)=x i := by simp
      simpa [he,negPart_eq_zero.mpr (hpos i)]⟩
  obtain ⟨w,hw⟩ := hreg z hza hzb
  refine ⟨-w.1,?_⟩
  have hh := (continuous_fst.tendsto w).comp hw
  simpa [z] using hh.neg

/-- Exact sequence-level equivalence; the forward theorem is stronger
and covers arbitrary directed index types. -/
theorem regular_seq_iff_KB :
    (∀ z : ℕ → E × ℝ,UAntitone z → UBounded z →
        ∃ w,Tendsto z atTop (𝓝 w)) ↔ KB E :=
  ⟨KB_of_regular_seq,fun h z ha hb => regular_antitone h z ha hb⟩

/-- Exact standard one-sided regularity for sequences is equivalent to KB,
and the preceding native forward implication covers arbitrary directed nets. -/
theorem standard_regular_seq_iff_KB :
    (∀ z : ℕ → E × ℝ, (∀ i j,i≤j→uLe (z i) (z j)) →
      (∃ u,∀ i,uLe (z i) u) → ∃ w,Tendsto z atTop (𝓝 w)) ↔ KB E := by
  constructor
  · intro h
    apply KB_of_regular_seq
    intro z ha hb
    obtain ⟨l,u,hu⟩ := hb
    obtain ⟨w,hw⟩ := h (fun i => -z i)
      (fun i j hij => (neg_contravariant (z i) (z j)).mpr (ha i j hij))
      ⟨-l,fun i => (neg_contravariant (z i) l).mpr (hu i).1⟩
    exact ⟨-w,by simpa only [neg_neg] using hw.neg⟩
  · intro h z hm hu
    obtain ⟨u,hu⟩ := hu
    exact regular_monotone_upper h z hm u hu

end P105
