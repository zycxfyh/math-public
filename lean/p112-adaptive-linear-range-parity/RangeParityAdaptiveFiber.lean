-- Independent candidate, UNCOMPILED. Linear-cell read-only tree submodel.
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Group.Hom.Defs

namespace RangeParityLinear
variable {V : Type*} [AddCommGroup V]
abbrev Form (V : Type*) [AddCommGroup V] := V →+ ZMod 2

inductive ReadTree (V : Type*) [AddCommGroup V] where
  | leaf (b : ZMod 2)
  | read (f : Form V) (zero one : ReadTree V)

namespace ReadTree
def run : ReadTree V → V → ZMod 2
  | .leaf b, _ => b
  | .read f l r, x => if f x = 0 then run l x else run r x

def trace : ReadTree V → V → List (Form V × ZMod 2)
  | .leaf _, _ => []
  | .read f l r, x =>
    (f, f x) :: (if f x = 0 then trace l x else trace r x)

theorem trace_consistent (T : ReadTree V) (x : V) :
    ∀ p ∈ T.trace x, p.1 x = p.2 := by
  induction T with
  | leaf b => simp [trace]
  | read f l r ihl ihr =>
    intro p hp
    simp only [trace, List.mem_cons] at hp
    rcases hp with rfl | hp
    · rfl
    · by_cases hz : f x = 0
      · exact ihl p (by simpa [hz] using hp)
      · exact ihr p (by simpa [hz] using hp)

-- The full adaptive transcript and leaf are determined by the answers on
-- the actual route, without constraining any untaken branch.
theorem same_if (T : ReadTree V) (x y : V)
    (h : ∀ p ∈ T.trace x, p.1 y = p.2) :
    T.trace y = T.trace x ∧ T.run y = T.run x := by
  induction T with
  | leaf b => simp [trace, run]
  | read f l r ihl ihr =>
    have hx : f y = f x := h (f, f x) (by simp [trace])
    by_cases hz : f x = 0
    · have hl : ∀ p ∈ l.trace x, p.1 y = p.2 := by
        intro p hp
        apply h p
        simp [trace, hz, hp]
      obtain ⟨ht, hr⟩ := ihl hl
      simp [trace, run, hx, hz, ht, hr]
    · have hr' : ∀ p ∈ r.trace x, p.1 y = p.2 := by
        intro p hp
        apply h p
        simp [trace, hz, hp]
      obtain ⟨ht, hr⟩ := ihr hr'
      simp [trace, run, hx, hz, ht, hr]

theorem trace_fiber_iff (T : ReadTree V) (x y : V) :
    T.trace y = T.trace x ↔ ∀ p ∈ T.trace x, p.1 y = p.2 := by
  constructor
  · intro h p hp
    exact T.trace_consistent y p (by rw [h]; exact hp)
  · intro h
    exact (T.same_if x y h).1

theorem shift_same (T : ReadTree V) (x v : V)
    (h : ∀ p ∈ T.trace x, p.1 v = 0) :
    T.trace (x + v) = T.trace x ∧ T.run (x + v) = T.run x := by
  apply T.same_if
  intro p hp
  rw [map_add, h p hp, add_zero, T.trace_consistent x p hp]

end ReadTree
end RangeParityLinear
