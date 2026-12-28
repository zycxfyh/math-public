import Lean

namespace LovaszMin

/-- A labeled finite simple graph. Symmetry identifies the two orientations
of an undirected edge; irreflexivity eliminates loops. -/
structure Graph (n : Nat) where
  adj : Fin n → Fin n → Bool
  symm : ∀ u v, adj u v = adj v u
  loopless : ∀ u, adj u u = false

/-- Deletion by none or by a singleton (exactly the allowed r=1 sets).
Every retained vertex has one distinct retained partner on an edge, and
partnering is involutive. Deleted vertices are fixed and unused. -/
def Matching {n : Nat} (g : Graph n) (d : Option (Fin n))
    (m : Fin n → Fin n) : Prop :=
  (∀ v, d = some v → m v = v) ∧
  (∀ v, d ≠ some v → d ≠ some (m v) ∧ m (m v) = v ∧ g.adj v (m v) = true)

def Perfect {n : Nat} (g : Graph n) (d : Option (Fin n)) : Prop :=
  ∃ m, Matching g d m

def Bipartite {n : Nat} (g : Graph n) : Prop :=
  ∃ c : Fin n → Bool, ∀ u v, g.adj u v = true → c u ≠ c v

def degree {n : Nat} (g : Graph n) (u : Fin n) : Nat :=
  (List.finRange n).countP (g.adj u)

def Violates {n : Nat} (g : Graph n) : Prop :=
  ∃ u v : Fin n, u ≠ v ∧ 3 ≤ degree g u ∧ 3 ≤ degree g v

def removeEdge {n : Nat} (g : Graph n) (a b : Fin n) : Graph n where
  adj u v := g.adj u v && !(decide ((u = a ∧ v = b) ∨ (u = b ∧ v = a)))
  symm u v := by
    rw [g.symm u v]
    have h : ((u = a ∧ v = b) ∨ (u = b ∧ v = a)) ↔
        ((v = a ∧ u = b) ∨ (v = b ∧ u = a)) := by
      constructor <;> intro h <;> rcases h with h | h
      · exact Or.inr ⟨h.2, h.1⟩
      · exact Or.inl ⟨h.2, h.1⟩
      · exact Or.inr ⟨h.2, h.1⟩
      · exact Or.inl ⟨h.2, h.1⟩
    simp only [h]
  loopless u := by simp [g.loopless]

def Admissible {n : Nat} (g : Graph n) (ds : Fin 3 → Option (Fin n)) : Prop :=
  ∀ i, Perfect g (ds i)

def Minimal {n : Nat} (g : Graph n) (ds : Fin 3 → Option (Fin n)) : Prop :=
  ∀ u v, g.adj u v = true → ∃ i, ¬ Perfect (removeEdge g u v) (ds i)

/-- A pairing relation, independent of a partner function: every retained
vertex has exactly one partner; every chosen ordered pair is reversed,
joins two retained vertices and is an edge of the simple graph. -/
def Pairing {n : Nat} (g : Graph n) (d : Option (Fin n))
    (r : Fin n → Fin n → Prop) : Prop :=
  (∀ u v, r u v → r v u) ∧
  (∀ u v, r u v → d ≠ some u ∧ d ≠ some v ∧ g.adj u v = true) ∧
  (∀ u, d ≠ some u → ∃ v, r u v ∧ ∀ w, r u w → w = v)

theorem matching_noFixed {n} {g : Graph n} {d m} (h : Matching g d m)
    {v : Fin n} (hv : d ≠ some v) : m v ≠ v := by
  intro he
  have ha := (h.2 v hv).2.2
  rw [he, g.loopless] at ha
  contradiction

theorem perfect_iff_pairing {n} (g : Graph n) (d : Option (Fin n)) :
    Perfect g d ↔ ∃ r, Pairing g d r := by
  classical
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨fun u v => d ≠ some u ∧ m u = v, ?_, ?_, ?_⟩
    · intro u v huv
      rcases hm.2 u huv.1 with ⟨ht, hi, _⟩
      rw [huv.2] at ht hi
      exact ⟨ht, hi⟩
    · intro u v huv
      rcases hm.2 u huv.1 with ⟨ht, _, he⟩
      rw [huv.2] at ht he
      exact ⟨huv.1, ht, he⟩
    · intro u hu
      exact ⟨m u, ⟨hu, rfl⟩, fun w hw => hw.2.symm⟩
  · rintro ⟨r, hr⟩
    let m : Fin n → Fin n := fun u =>
      if h : d = some u then u else Classical.choose (hr.2.2 u h)
    have mr (u : Fin n) (hu : d ≠ some u) : r u (m u) := by
      simp only [m, dif_neg hu]
      exact (Classical.choose_spec (hr.2.2 u hu)).1
    refine ⟨m, ?_, ?_⟩
    · intro u hu
      simp [m, hu]
    · intro u hu
      have hru := mr u hu
      have hv := (hr.2.1 u (m u) hru).2.1
      have he := (hr.2.1 u (m u) hru).2.2
      have hrv := mr (m u) hv
      have hback := hr.1 u (m u) hru
      obtain ⟨k, hk, uniq⟩ := hr.2.2 (m u) hv
      exact ⟨hv, (uniq (m (m u)) hrv).trans (uniq u hback).symm, he⟩

#print axioms matching_noFixed
#print axioms perfect_iff_pairing
end LovaszMin
