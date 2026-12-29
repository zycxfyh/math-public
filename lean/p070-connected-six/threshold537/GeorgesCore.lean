import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Tauto

/-!
# Georges–Kelmans finite native decision-tree checker
Reuses exact MIT Horton root-free checker from Hossain/Claude (upstream PR3728, 27a25a7...),
with graph constants replaced by 50/75 and primary numerical incidence from
Grünbaum configuration Table2; J. P. Georges 1989 and independent Kelmans.
No graph minimality theorem is claimed here.
-/

namespace ConnectedEdgePartitions.Georges

/-- First end of the edge with number `e`. -/
def eu (e : ℕ) : ℕ := 785312994238368147746885925595602386823384671358611411859143259034114780677131810188951887252195180781380750618824403969213376615428171 / 64 ^ e % 64

/-- Second end of the edge with number `e`. -/
def ev (e : ℕ) : ℕ := 2261275855098696290809749509252890040035637740161513592447719113544898883107438816536512696678420770393619029722022844348027799228487257 / 64 ^ e % 64

/-- The three edges at the vertex `j`. -/
def inc (j k : ℕ) : ℕ := 7028736010410188189790990679155960339418590167980743856599019376953855188940114746829566459639814395638439372417425093538068428306566216962497157475381739569230591461632659564579529656807928120102128629675810171309409085048095805494225787865986450697123721019354361366432290631950689212643399142210678534740183634052 / 128 ^ (3 * j + k) % 128

/-- Exactly two edges of `x` at every vertex other than `0`. -/
def DegTwo (x : ℕ → Bool) : Prop :=
  ∀ j < 50, j ≠ 0 → (x (inc j 0)).toNat + (x (inc j 1)).toNat + (x (inc j 2)).toNat = 2

/-- Every cut of the graph contains an edge of `x`. -/
def CutEdge (x : ℕ → Bool) : Prop :=
  ∀ S : ℕ → Prop, (∃ j < 50, S j) → (∃ j < 50, ¬ S j) →
    ∃ e < 75, x e = true ∧ ¬ (S (eu e) ↔ S (ev e))

/-- Decision trees. `b e l r` asks whether the edge `e` is used, `v j` and `s S` are
contradictions at a vertex and at a cut, and `o S` is an outcome. -/
inductive Tree
  | b (e : ℕ) (l r : Tree)
  | v (j : ℕ)
  | s (S : ℕ)
  | o (S : ℕ)

/-- All edges with exactly one end in `S`, except those in `ex`, are in `f`. -/
def closed (ex : List ℕ) (f S : ℕ) : Bool :=
  (List.range 75).all fun e =>
    ex.contains e || (S.testBit (eu e) == S.testBit (ev e)) || f.testBit e

/-- The checker. The masks `t` and `f` record the used and the unused edges. -/
def check (G : ℕ → ℕ → ℕ → Bool) : Tree → ℕ → ℕ → Bool
  | .b e l r, t, f => check G l (t ||| 2 ^ e) f && check G r t (f ||| 2 ^ e)
  | .v j, t, f => decide (j < 50) && decide (j ≠ 0) &&
      ((t.testBit (inc j 0) && t.testBit (inc j 1) && t.testBit (inc j 2)) ||
        (f.testBit (inc j 0) && f.testBit (inc j 1)) ||
        (f.testBit (inc j 0) && f.testBit (inc j 2)) ||
        (f.testBit (inc j 1) && f.testBit (inc j 2)))
  | .s S, _, f => ((List.range 50).any fun j => S.testBit j) &&
      ((List.range 50).any fun j => !S.testBit j) && closed [] f S
  | .o S, t, f => G t f S

/-- `x` agrees with the two masks. -/
def Agree (x : ℕ → Bool) (t f : ℕ) : Prop :=
  (∀ e, t.testBit e = true → x e = true) ∧ ∀ e, f.testBit e = true → x e = false

theorem closed_spec {ex : List ℕ} {f S : ℕ} (h : closed ex f S = true) {e : ℕ} (he : e < 75)
    (hex : e ∉ ex) (hS : S.testBit (eu e) ≠ S.testBit (ev e)) : f.testBit e = true := by
  have := (List.all_eq_true.1 h) e (List.mem_range.2 he)
  simp only [Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at this
  tauto

theorem check_sound {x : ℕ → Bool} (hd : DegTwo x) (hc : CutEdge x) {G : ℕ → ℕ → ℕ → Bool} :
    ∀ (T : Tree) (t f : ℕ), Agree x t f → check G T t f = true →
      ∃ t f S, Agree x t f ∧ G t f S = true
  | .b e l r, t, f, ha, h => by
    simp only [check, Bool.and_eq_true] at h
    cases hx : x e
    · refine check_sound hd hc r t _ ⟨ha.1, fun e' he' => ?_⟩ h.2
      simp only [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq] at he'
      rcases he' with he' | rfl
      · exact ha.2 e' he'
      · exact hx
    · refine check_sound hd hc l _ f ⟨fun e' he' => ?_, ha.2⟩ h.1
      simp only [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq] at he'
      rcases he' with he' | rfl
      · exact ha.1 e' he'
      · exact hx
  | .v j, t, f, ha, h => by
    simp only [check, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hj, h0⟩, h⟩ := h
    have := hd j hj h0
    rcases h with ((⟨⟨h1, h2⟩, h3⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩
    · rw [ha.1 _ h1, ha.1 _ h2, ha.1 _ h3] at this
      simp at this
    all_goals
      rw [ha.2 _ h1, ha.2 _ h2] at this
      have h3 := Bool.toNat_le (x (inc j 0))
      have h4 := Bool.toNat_le (x (inc j 1))
      have h5 := Bool.toNat_le (x (inc j 2))
      simp only [Bool.toNat_false] at this
      omega
  | .s S, t, f, ha, h => by
    simp only [check, Bool.and_eq_true, List.any_eq_true, List.mem_range] at h
    obtain ⟨⟨h1, j, hj, h2⟩, h3⟩ := h
    obtain ⟨e, he, hxe, hS⟩ := hc (fun j => S.testBit j = true) h1 ⟨j, hj, by simpa using h2⟩
    have := ha.2 e (closed_spec h3 he (by simp) fun h => hS (by rw [h]))
    simp [hxe] at this
  | .o S, t, f, ha, h => ⟨t, f, S, ha, h⟩


/-- Decidable exact left piece boundary outcome. -/
def leftOutcome (t f S : ℕ) : Bool :=
  (t.testBit 4 && f.testBit 22 && t.testBit 37 && f.testBit 40) ||
  (f.testBit 4 && t.testBit 22 && f.testBit 37 && t.testBit 40) ||
  (t.testBit 4 && t.testBit 22 && t.testBit 37 && t.testBit 40 && S.testBit 26 && !S.testBit 32 && !S.testBit 6 && S.testBit 11 &&
    ((List.range 50).all fun j => !S.testBit j || ([1,2,3,4,5,6,7,8,9,10,11,25,26,27,28,29,30,31,32,33,34,35] : List ℕ).contains j) && closed [4,40] f S)

/-- Decidable exact right piece boundary outcome. -/
def rightOutcome (t f S : ℕ) : Bool :=
  (t.testBit 38 && f.testBit 39 && t.testBit 51 && f.testBit 65) ||
  (f.testBit 38 && t.testBit 39 && f.testBit 51 && t.testBit 65) ||
  (t.testBit 38 && t.testBit 39 && t.testBit 51 && t.testBit 65 && S.testBit 21 && !S.testBit 16 && !S.testBit 42 && S.testBit 46 &&
    ((List.range 50).all fun j => !S.testBit j || ([14,15,16,17,18,19,20,21,22,23,24,39,40,41,42,43,44,45,46,47,48,49] : List ℕ).contains j) && closed [38,65] f S)

end ConnectedEdgePartitions.Georges
