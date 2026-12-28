/-
SPDX-License-Identifier: Apache-2.0
Quantitative completion in the degree-state model. Each state has an actual
admissible tree. A trace specifies changes of vertices and degrees, not the
implementation of the edge search or the cost of executing Python.
-/
import MathResearch.Progress

namespace LocalTransfer
open Finset OreTree OreTree.Tr
open OreTree.Mx (C0)
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S U W X : Finset V} {d e f : V → ℕ} {k : ℕ}

/-- Leaves with no neighbours still outside. -/
def settled (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (d : V → ℕ) : Finset V :=
  {v ∈ U | d v = 1 ∧ dR G U v = 0}

def score (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (d : V → ℕ) : ℕ :=
  #U + #(settled G U d)

/-- One degree-state transition. A fork adds two leaves, a swing changes
two old degrees and keeps the vertex set. Both require a tree witness. -/
inductive Move (G : SimpleGraph V) [DecidableRel G.Adj] (S U : Finset V) (d : V → ℕ) :
    Finset V → (V → ℕ) → Prop where
  | fork {a y z : V} (ha : a ∈ U) (da : d a = 1) (hy : y ∉ U) (hz : z ∉ U) (hyz : y ≠ z)
      (h : Adm G S (insert z (insert y U)) (forkDegree d a y z)) :
      Move G S U d (insert z (insert y U)) (forkDegree d a y z)
  | swing {e : V → ℕ} (h : Adm G S U e) (change : Swing G U d e) :
      Move G S U d U e

theorem Move.after (step : Move G S U d W e) : Adm G S W e := by
  cases step with
  | fork _ _ _ _ _ h => exact h
  | swing h _ => exact h

/-- An uncompleted admissible state always has a next move under the hypotheses. -/
theorem move_exists (hO : Ore G) (hS : Even #S) (h : Adm G S U d)
    (proper : U ≠ univ) : ∃ W e, Move G S U d W e := by
  classical
  by_contra hn
  have blocked : Stuck G S U d := by
    refine ⟨h, ?_⟩
    intro a y z ha da hy hz hyz adm
    exact hn ⟨_,_,.fork ha da hy hz hyz adm⟩
  obtain ⟨e,he,hc,_⟩ := blocked.smaller hO (blocked.two_missing hS proper)
  exact hn ⟨_,e,.swing he hc⟩

theorem inactive_mono (sub : U ⊆ W) {v : V} (hv : dR G U v = 0) : dR G W v = 0 := by
  refine card_eq_zero.mpr (filter_eq_empty_iff.mpr ?_)
  intro w hw vw
  have o : w ∉ U := fun h => mem_compl.mp hw (sub h)
  have p : 0 < dR G U v := card_pos.mpr ⟨w,mem_filter.mpr ⟨mem_compl.mpr o, vw⟩⟩
  omega

/-- A fork can lose at most one settled leaf. No leaf settled before a
swing is lost, and the old branch settles as a new leaf. -/
theorem Move.gain (step : Move G S U d W e) : score G U d + 1 ≤ score G W e := by
  classical
  unfold score
  cases step with
  | @fork a y z ha da hy hz hyz adm =>
    let X := insert z (insert y U)
    have sub : U ⊆ X := fun w hw => mem_insert_of_mem (mem_insert_of_mem hw)
    have keep : (settled G U d).erase a ⊆ settled G X (forkDegree d a y z) := by
      intro v hv
      obtain ⟨va,old⟩ := mem_erase.mp hv
      obtain ⟨vu,d1,zero⟩ := mem_filter.mp old
      have vy : v ≠ y := fun t => hy (t ▸ vu)
      have vz : v ≠ z := fun t => hz (t ▸ vu)
      exact mem_filter.mpr ⟨sub vu, by simp [forkDegree,vz,vy,va,d1],inactive_mono sub zero⟩
    have le := card_le_card keep
    rw [card_erase_eq_ite] at le
    have hz' : z ∉ insert y U := by simp [hyz.symm,hz]
    rw [card_insert_of_notMem hz',card_insert_of_notMem hy]
    dsimp [X] at le
    split_ifs at le <;> omega
  | @swing e adm change =>
    obtain ⟨a,ha,c,hc,da,live,ea,ec,same⟩ := change
    obtain ⟨cu,dc,zero⟩ := mem_filter.mp hc
    have fresh : c ∉ settled G U d := by simp [settled, dc]
    have keep : insert c (settled G U d) ⊆ settled G U e := by
      intro v hv
      rcases mem_insert.mp hv with rfl|old
      · exact mem_filter.mpr ⟨cu,ec,zero⟩
      obtain ⟨vu,d1,az⟩ := mem_filter.mp old
      have va : v ≠ a := fun eq => live (eq ▸ az)
      have vc : v ≠ c := by intro eq; subst v; omega
      exact mem_filter.mpr ⟨vu,(same v va vc).trans d1,az⟩
    have le := card_le_card keep
    rw [card_insert_of_notMem fresh] at le
    omega


/-- Bounds on the number of vertices, and on the number of settled leaves,
for every state with an admissible tree. -/
theorem state_bounds (h : Adm G S U d) :
    Fintype.card V + 2 ≤ #U + #S ∧ 2 * #(settled G U d) ≤ #S + 2 := by
  classical
  have total := h.tree.sum
  have twos : 2 * #U = ∑ _v ∈ U, (2 : ℕ) := by simp [Nat.mul_comm]
  have lower : 2 * #U ≤ (∑ v ∈ U, d v) + #{v ∈ U | v ∈ S} := by
    rw [twos, card_filter, ← sum_add_distrib]
    refine sum_le_sum fun v hv => ?_
    by_cases vs : v ∈ S
    · have := h.odd v hv vs
      simp [vs]
      omega
    · simp [vs,h.even v hv vs]
  have upper : (∑ v ∈ U, d v) + 2 * #(settled G U d) ≤ 2 * #U + #{v ∈ U | v ∈ S} := by
    unfold settled
    rw [twos, card_filter, card_filter, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun v hv => ?_
    by_cases vs : v ∈ S
    · have := h.odd v hv vs
      split_ifs <;> omega
    · simp [vs,h.even v hv vs]
  have cover : U ∪ S = univ := by
    apply eq_univ_of_forall
    intro v
    by_cases vs : v ∈ S
    · exact mem_union_right _ vs
    · exact mem_union_left _ (h.cover v vs)
  have split : U.filter (· ∈ S) = U ∩ S := by ext; simp
  have union := card_union_add_card_inter U S
  rw [cover,card_univ,← split] at union
  have size := card_le_univ U
  constructor <;> omega

/-- A sequence of degree states. Every target of every step has a tree witness. -/
inductive Route (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    Finset V → (V → ℕ) → Finset V → (V → ℕ) → ℕ → Prop where
  | nil {U : Finset V} {d : V → ℕ} : Route G S U d U d 0
  | cons {U W X : Finset V} {d e f : V → ℕ} {k : ℕ} (step : Move G S U d W e) (tail : Route G S W e X f k) :
      Route G S U d X f (k+1)

theorem Route.effect (route : Route G S U d W e k) (h : Adm G S U d) :
    Adm G S W e ∧ score G U d + k ≤ score G W e := by
  induction route with
  | nil => exact ⟨h,by simp⟩
  | cons step tail ih =>
    obtain ⟨fin,le⟩ := ih step.after
    have gain := step.gain
    exact ⟨fin,by omega⟩

/-- This bound holds for every prefix, independently of the choices of legal moves. -/
theorem Route.bound (route : Route G S U d W e k) (h : Adm G S U d) :
    2 * (k + 1 + #(settled G U d)) ≤ 3 * #S := by
  obtain ⟨fin,le⟩ := route.effect h
  unfold score at le
  have size := card_le_univ W
  have start := (state_bounds h).1
  have cap := (state_bounds fin).2
  omega

theorem score_upper (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (d : V → ℕ) :
    score G U d ≤ 2 * Fintype.card V := by
  have a := card_le_univ U
  have b := card_le_univ (settled G U d)
  unfold score
  omega

theorem finish_with_fuel (hO : Ore G) (hS : Even #S) (h : Adm G S U d)
    (fuel : ℕ) (room : 2 * Fintype.card V ≤ score G U d + fuel) :
    ∃ f k, Route G S U d univ f k := by
  classical
  induction fuel generalizing U d with
  | zero =>
    by_cases done : U = univ
    · subst U; exact ⟨d,0,.nil⟩
    obtain ⟨W,e,step⟩ := move_exists hO hS h done
    have gain := step.gain
    have cap := score_upper G W e
    omega
  | succ fuel ih =>
    by_cases done : U = univ
    · subst U; exact ⟨d,0,.nil⟩
    obtain ⟨W,e,step⟩ := move_exists hO hS h done
    have gain := step.gain
    obtain ⟨f,k,tail⟩ := ih step.after (by omega)
    exact ⟨f,k+1,.cons step tail⟩

/-- From any admissible input one reaches a full state in at most
3*|S|/2 - 1 - |settled| moves. The bound is on degree updates. -/
theorem bounded_completion (hO : Ore G) (hS : Even #S) (h : Adm G S U d) :
    ∃ f k, Route G S U d univ f k ∧ Adm G S univ f ∧
      2 * (k + 1 + #(settled G U d)) ≤ 3 * #S := by
  obtain ⟨f,k,run⟩ := finish_with_fuel hO hS h (2 * Fintype.card V) (by omega)
  exact ⟨f,k,run,(run.effect h).1,run.bound h⟩

/-- A conditional work bound. The assumptions explicitly charge at most
a*n² to setup and b*n to each round. This does not cost a particular program. -/
theorem Route.charged_work (route : Route G S U d W e k) (h : Adm G S U d)
    (a b work : ℕ)
    (charge : work ≤ a * (Fintype.card V)^2 + k * (b * Fintype.card V)) :
    2 * work ≤ (2*a + 3*b) * (Fintype.card V)^2 := by
  have lim := route.bound h
  have sn := card_le_univ S
  have rk : 2*k ≤ 3*Fintype.card V := by omega
  calc
    2 * work ≤ 2 * (a * (Fintype.card V)^2 + k * (b * Fintype.card V)) :=
      Nat.mul_le_mul_left 2 charge
    _ = 2*a*(Fintype.card V)^2 + 2*k*(b*Fintype.card V) := by ring
    _ ≤ 2*a*(Fintype.card V)^2 + 3*Fintype.card V*(b*Fintype.card V) :=
      Nat.add_le_add_left (Nat.mul_le_mul_right _ rk) _
    _ = (2*a + 3*b) * (Fintype.card V)^2 := by ring

end LocalTransfer

