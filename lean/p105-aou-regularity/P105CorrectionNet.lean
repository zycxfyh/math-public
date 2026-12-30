import P105CorrectionSeq
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Tactic.Push
import Mathlib.Tactic.Linarith

/-! Candidate, uncompiled. No countable cofinality hypothesis on the directed index. -/
open Filter
open scoped Topology
namespace P105

/-- A directed net is Cauchy if every increasing sequence of its indices yields a
convergent sequence of values. This uses the original net, not a cofinal sequence. -/
theorem cauchy_of_all_chain_convergent {X ι : Type*} [MetricSpace X]
    [Preorder ι] [IsDirectedOrder ι] [Nonempty ι] (f : ι → X)
    (h : ∀ u : ℕ → ι, Monotone u → ∃ z, Tendsto (fun n => f (u n)) atTop (𝓝 z)) :
    Cauchy (map f atTop) := by
  classical
  by_cases hsmall : ∀ ε : ℝ, 0 < ε → ∃ i : ι, ∀ j, i ≤ j → dist (f i) (f j) < ε
  · refine Metric.cauchy_iff.mpr ⟨inferInstance, ?_⟩
    intro ε hε
    obtain ⟨i,hi⟩ := hsmall (ε/2) (by linarith)
    refine ⟨Metric.ball (f i) (ε/2), ?_, ?_⟩
    · change ∀ᶠ j in atTop, f j ∈ Metric.ball (f i) (ε/2)
      filter_upwards [eventually_ge_atTop i] with j hj
      rw [Metric.mem_ball,dist_comm]
      exact hi j hj
    · intro a ha b hb
      have ha' := Metric.mem_ball.mp ha
      have hb' := Metric.mem_ball.mp hb
      have ht := dist_triangle_right a b (f i)
      linarith
  · push_neg at hsmall
    obtain ⟨ε,hε,hbad⟩ := hsmall
    choose next hnext hdist using hbad
    let u : ℕ → ι := Nat.rec (Classical.choice (inferInstance : Nonempty ι)) (fun _ i => next i)
    have hm : Monotone u := monotone_nat_of_le_succ (fun n => hnext (u n))
    obtain ⟨z,hz⟩ := h u hm
    have hc : CauchySeq (fun n => f (u n)) := hz.cauchySeq
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hc ε hε
    exfalso
    exact (not_lt_of_ge (hdist (u N))) (hN N le_rfl (N+1) (Nat.le_succ _))

variable {E ι : Type*} [NormedAddCommGroup E] [Lattice E]
    [HasSolidNorm E] [IsOrderedAddMonoid E] [CompleteSpace E]
    [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]

theorem almost_antitone_net (hKB : KB E) (x : ι → E) (a : ι → ℝ)
    (ha : ∀ i,0≤a i) (hx : ∃ B : ℝ,∀ i,‖x i‖≤B)
    (hstep : ∀ i j,i≤j → ‖posPart (x j-x i)‖≤a i-a j) :
    ∃ z : E,Tendsto x atTop (𝓝 z) := by
  apply cauchy_map_iff_exists_tendsto.mp
  apply cauchy_of_all_chain_convergent
  intro u hu
  obtain ⟨B,hB⟩ := hx
  apply almost_antitone_seq hKB (fun n => x (u n)) (fun n => a (u n))
      (fun n => ha (u n)) ⟨B,fun n => hB (u n)⟩
  intro n
  exact hstep _ _ (hu (Nat.le_succ n))

end P105
