/- Candidate, not yet kernel compiled.
   Original binary da-tree guards are imported unchanged from the verified height-three work.
   Wilhelm arXiv:2608.27416v2, Lemmas 4.2 and 5.1--5.3.
-/
import Mathlib.Tactic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Height3OriginalInterface
set_option autoImplicit false

open scoped BigOperators
namespace NCIHeight4
open NCIHeight3.Poset
noncomputable section
attribute [local instance] Classical.propDecidable

variable {α X E : Type}

def bit (s : α → Bool) (v : α) : Int := if s v then 1 else 0

theorem bit_nonneg (s : α → Bool) (v : α) : 0 ≤ bit s v := by
  cases h : s v <;> simp [bit, h]

theorem bit_le_one (s : α → Bool) (v : α) : bit s v ≤ 1 := by
  cases h : s v <;> simp [bit, h]

theorem bit_plus (s t : α → Bool) (h : ∀ v, t v = true → s v = false)
    (v : α) : bit (fun x => s x || t x) v = bit s v + bit t v := by
  cases hs : s v <;> cases ht : t v <;> simp_all [bit]

theorem bit_minus (s t : α → Bool) (h : ∀ v, t v = true → s v = true)
    (v : α) : bit (fun x => s x && !t x) v = bit s v - bit t v := by
  cases hs : s v <;> cases ht : t v <;> simp_all [bit]

/-- The blocked-line equation directly on Boolean states. Each selected pair
    contributes its own switch minus its two endpoints' switches. -/
def lineResidual (A : X → α) (B : α) (C : E → α)
    (line : Finset X) (pairs : Finset E) (endpoints : E → Finset X)
    (s : α → Bool) : Int :=
  bit s B - (∑ q ∈ line, bit s (A q)) -
    ∑ e ∈ pairs, (bit s (C e) - ∑ q ∈ endpoints e, bit s (A q))

theorem residual_plus (A : X → α) (B : α) (C : E → α)
    (line : Finset X) (pairs : Finset E) (endpoints : E → Finset X)
    (s t : α → Bool) (h : ∀ v, t v = true → s v = false) :
    lineResidual A B C line pairs endpoints (fun x => s x || t x) =
      lineResidual A B C line pairs endpoints s +
      lineResidual A B C line pairs endpoints t := by
  classical
  simp only [lineResidual, bit_plus s t h, Finset.sum_add_distrib]
  have he : ∀ e : E,
      bit s (C e) + bit t (C e) -
          ((∑ q ∈ endpoints e, bit s (A q)) + (∑ q ∈ endpoints e, bit t (A q))) =
      (bit s (C e) - ∑ q ∈ endpoints e, bit s (A q)) +
          (bit t (C e) - ∑ q ∈ endpoints e, bit t (A q)) := by
    intro e
    ring
  simp only [he, Finset.sum_add_distrib]
  ring

theorem residual_minus (A : X → α) (B : α) (C : E → α)
    (line : Finset X) (pairs : Finset E) (endpoints : E → Finset X)
    (s t : α → Bool) (h : ∀ v, t v = true → s v = true) :
    lineResidual A B C line pairs endpoints (fun x => s x && !t x) =
      lineResidual A B C line pairs endpoints s -
      lineResidual A B C line pairs endpoints t := by
  classical
  simp only [lineResidual, bit_minus s t h, Finset.sum_sub_distrib]
  have he : ∀ e : E,
      bit s (C e) - bit t (C e) -
          ((∑ q ∈ endpoints e, bit s (A q)) - (∑ q ∈ endpoints e, bit t (A q))) =
      (bit s (C e) - ∑ q ∈ endpoints e, bit s (A q)) -
          (bit t (C e) - ∑ q ∈ endpoints e, bit t (A q)) := by
    intro e
    ring
  ring

/-- Genuine proof obligation for the future finite-plane lattice is only the
    residual on allowed principal leaves, not on arbitrary trees. -/
theorem residual_tree (P : FiniteBoundedPoset α) (mu : α → Int)
    (A : X → α) (B : α) (C : E → α)
    (line : Finset X) (pairs : Finset E) (endpoints : E → Finset X)
    (leaf : ∀ v, LeafAllowed P mu v →
      lineResidual A B C line pairs endpoints (fun x => P.leB x v) = 0)
    {d : DaTree α} {s : α → Bool} (h : DaEvaluates P mu d s) :
    lineResidual A B C line pairs endpoints s = 0 := by
  induction h with
  | empty => simp [lineResidual, bit]
  | principal v allowed => exact leaf v allowed
  | @plus l r s t hl hr guard ihl ihr =>
    rw [residual_plus A B C line pairs endpoints s t guard, ihl, ihr]
    norm_num
  | @minus l r s t hl hr guard ihl ihr =>
    rw [residual_minus A B C line pairs endpoints s t guard, ihl, ihr]
    norm_num

/-- The blocking statement, as a precise count of selected points on a line.
    All pair endpoints are marked. If no marked point is selected and the
    residual vanishes, at most one line point can belong to the node. -/
theorem blocked_count (A : X → α) (B : α) (C : E → α)
    (line marked : Finset X) (pairs : Finset E) (endpoints : E → Finset X)
    (marked_endpoints : ∀ e ∈ pairs, endpoints e ⊆ marked)
    (s : α → Bool) (zero : lineResidual A B C line pairs endpoints s = 0)
    (absent : ∀ q ∈ marked, s (A q) = false) :
    (∑ q ∈ line, bit s (A q)) ≤ 1 := by
  classical
  have hn : ∀ e ∈ pairs, (∑ q ∈ endpoints e, bit s (A q)) = 0 := by
    intro e he
    apply Finset.sum_eq_zero
    intro q hq
    simp [bit, absent q (marked_endpoints e he hq)]
  have hs : 0 ≤ ∑ e ∈ pairs,
      (bit s (C e) - ∑ q ∈ endpoints e, bit s (A q)) := by
    apply Finset.sum_nonneg
    intro e he
    rw [hn e he, sub_zero]
    exact bit_nonneg s (C e)
  have hb := bit_le_one s B
  unfold lineResidual at zero
  omega

variable [Fintype X] [DecidableEq X]

def project (A : X → α) (s : α → Bool) : Finset X :=
  Finset.univ.filter (fun q => s (A q) = true)

theorem project_plus (A : X → α) (s t : α → Bool) :
    project A (fun x => s x || t x) = project A s ∪ project A t := by
  ext q
  simp [project, Bool.or_eq_true]

theorem project_disjoint (A : X → α) (s t : α → Bool)
    (h : ∀ v, t v = true → s v = false) :
    Disjoint (project A s) (project A t) := by
  refine Finset.disjoint_left.mpr ?_
  intro q hq ht
  have h1 : s (A q) = true := by simpa [project] using hq
  have h2 : t (A q) = true := by simpa [project] using ht
  rw [h (A q) h2] at h1
  contradiction

theorem project_minus_subset (A : X → α) (s t : α → Bool) :
    project A (fun x => s x && !t x) ⊆ project A s := by
  intro q h
  simp [project, Bool.and_eq_true] at h ⊢
  exact h.1

/-- Equivalent direct proof of the medium-node obstruction: if no admissible
    projection has cardinality in [N,2N-2], every legal subtree has <N points.
    Unlike left-linear toggling this proves the obstruction for arbitrary trees. -/
theorem all_trees_small (P : FiniteBoundedPoset α) (mu : α → Int)
    (A : X → α) (N : Nat) (hN : 2 ≤ N)
    (Admissible : Finset X → Prop)
    (leaf : ∀ v, LeafAllowed P mu v →
      (project A (fun x => P.leB x v)).card ≤ 1)
    (good : ∀ {d : DaTree α} {s : α → Bool},
      DaEvaluates P mu d s → Admissible (project A s))
    (forbid : ∀ T, N ≤ T.card → T.card ≤ 2*N-2 → ¬ Admissible T)
    {d : DaTree α} {s : α → Bool} (h : DaEvaluates P mu d s) :
    (project A s).card < N := by
  induction h with
  | empty =>
    simp [project]
    omega
  | principal v allowed =>
    have hv := leaf v allowed
    omega
  | @plus l r s t hl hr guard ihl ihr =>
    have hcard :
        (project A (fun x => s x || t x)).card =
          (project A s).card + (project A t).card := by
      rw [project_plus, Finset.card_union_of_disjoint (project_disjoint A s t guard)]
    by_contra hn
    have lower : N ≤ (project A (fun x => s x || t x)).card := by omega
    have upper : (project A (fun x => s x || t x)).card ≤ 2*N-2 := by omega
    exact forbid _ lower upper (good (DaEvaluates.plus hl hr guard))
  | @minus l r s t hl hr guard ihl ihr =>
    exact lt_of_le_of_lt (Finset.card_le_card (project_minus_subset A s t)) ihl

/-- Actual target of the previously verified NCI poset interface. No new tree
    or evaluation relation is introduced. -/
theorem no_winning_tree (P : FiniteBoundedPoset α) (mu : α → Int)
    (A : X → α) (N : Nat) (hN : 2 ≤ N)
    (hX : N ≤ Fintype.card X) (notTop : ∀ q, A q ≠ P.top)
    (Admissible : Finset X → Prop)
    (leaf : ∀ v, LeafAllowed P mu v →
      (project A (fun x => P.leB x v)).card ≤ 1)
    (good : ∀ {d : DaTree α} {s : α → Bool},
      DaEvaluates P mu d s → Admissible (project A s))
    (forbid : ∀ T, N ≤ T.card → T.card ≤ 2*N-2 → ¬ Admissible T) :
    ¬ ∃ d : DaTree α, DaEvaluates P mu d (target P) := by
  classical
  rintro ⟨d, hd⟩
  have small := all_trees_small P mu A N hN Admissible leaf @good forbid hd
  have hproj : project A (target P) = Finset.univ := by
    ext q
    simp [project, target, notTop q]
  rw [hproj, Finset.card_univ] at small
  omega

end
end NCIHeight4
