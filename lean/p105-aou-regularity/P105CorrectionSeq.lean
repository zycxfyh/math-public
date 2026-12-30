import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-! P105: almost-monotone sequence in a KB Banach lattice.
Uncompiled candidate for the AOU unitization problem; no assumptions on JB product. -/
open Filter
open scoped Topology
namespace P105

variable {E : Type*} [NormedAddCommGroup E] [Lattice E]
    [HasSolidNorm E] [IsOrderedAddMonoid E]

/-- The actual KB property, expressed using native monotone sequences and norm topology. -/
def KB (E : Type*) [NormedAddCommGroup E] [PartialOrder E] : Prop :=
  ∀ u : ℕ → E, Monotone u → (∀ n, 0 ≤ u n) →
    (∃ B : ℝ, ∀ n, ‖u n‖ ≤ B) → ∃ z : E, Tendsto u atTop (𝓝 z)

def accum (u : ℕ → E) : ℕ → E
  | 0 => 0
  | n+1 => accum u n+u n

theorem accum_nonneg {u : ℕ → E} (hu : ∀ n,0≤u n) (n : ℕ) :
    0≤accum u n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact add_nonneg ih (hu n)

theorem accum_monotone {u : ℕ → E} (hu : ∀ n,0≤u n) : Monotone (accum u) := by
  apply monotone_nat_of_le_succ
  intro n
  exact le_add_of_nonneg_right (hu n)

theorem accum_norm_bound {u : ℕ → E} {a : ℕ → ℝ}
    (hu : ∀ n,‖u n‖≤a n-a (n+1)) (n : ℕ) : ‖accum u n‖≤a 0-a n := by
  induction n with
  | zero => simp [accum]
  | succ n ih =>
    calc
      ‖accum u (n+1)‖ ≤ ‖accum u n‖+‖u n‖ := norm_add_le _ _
      _ ≤ a 0-a (n+1) := by have h := hu n; linarith

def positiveIncrements (x : ℕ → E) (n : ℕ) : E :=
  posPart (x (n+1)-x n)
def negativeIncrements (x : ℕ → E) (n : ℕ) : E :=
  negPart (x (n+1)-x n)

theorem increments_diff (x : ℕ → E) (n : ℕ) :
    positiveIncrements x n-negativeIncrements x n=x (n+1)-x n :=
  posPart_sub_negPart _

theorem corrected_decomposition (x : ℕ → E) (n : ℕ) :
    x n=x 0+accum (positiveIncrements x) n-accum (negativeIncrements x) n := by
  induction n with
  | zero => simp [accum]
  | succ n ih =>
    calc
      x (n+1)=x n+(positiveIncrements x n-negativeIncrements x n) := by
        rw [increments_diff]; abel
      _ = x 0+accum (positiveIncrements x) (n+1)-accum (negativeIncrements x) (n+1) := by
        rw [ih]
        simp only [accum]
        abel

/-- Positive increments are paid for by the decreasing scalar coordinate.
Both positive and negative sums are increasing, norm-bounded KB sequences. -/
theorem almost_antitone_seq (hKB : KB E) (x : ℕ → E) (a : ℕ → ℝ)
    (ha : ∀ n,0≤a n) (hx : ∃ B : ℝ,∀ n,‖x n‖≤B)
    (hstep : ∀ n,‖positiveIncrements x n‖≤a n-a (n+1)) :
    ∃ z : E,Tendsto x atTop (𝓝 z) := by
  obtain ⟨B,hB⟩ := hx
  let P := accum (positiveIncrements x)
  let Q := accum (negativeIncrements x)
  have hp : ∀ n,0≤positiveIncrements x n := fun n => posPart_nonneg _
  have hq : ∀ n,0≤negativeIncrements x n := fun n => negPart_nonneg _
  have hP : ∀ n,‖P n‖≤a 0 := by
    intro n
    have h := accum_norm_bound hstep n
    have ha' := ha n
    dsimp [P]
    linarith
  have hQ : ∀ n,‖Q n‖≤‖x 0‖+a 0+B := by
    intro n
    have he : Q n=x 0+P n-x n := by
      dsimp [P,Q]
      rw [corrected_decomposition x n]
      abel
    rw [he]
    calc
      ‖x 0+P n-x n‖ ≤ ‖x 0+P n‖+‖x n‖ := norm_sub_le _ _
      _ ≤ (‖x 0‖+‖P n‖)+‖x n‖ := add_le_add_left (norm_add_le _ _) _
      _ ≤ ‖x 0‖+a 0+B := by have hp' := hP n; have hb' := hB n; linarith
  obtain ⟨p,hp'⟩ := hKB P (accum_monotone hp) (accum_nonneg hp) ⟨a 0,hP⟩
  obtain ⟨q,hq'⟩ := hKB Q (accum_monotone hq) (accum_nonneg hq) ⟨‖x 0‖+a 0+B,hQ⟩
  refine ⟨x 0+p-q,?_⟩
  have h : Tendsto (fun n => x 0+P n-Q n) atTop (𝓝 (x 0+p-q)) :=
    (tendsto_const_nhds.add hp').sub hq'
  have he : (fun n => x 0+P n-Q n)=x := funext fun n => (corrected_decomposition x n).symm
  rwa [he] at h

end P105

