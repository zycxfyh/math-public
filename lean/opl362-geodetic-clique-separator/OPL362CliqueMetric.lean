-- UNCOMPILED: finite/unweighted geodesic interval consequences.
import Mathlib.Data.Nat.Basic
import Mathlib.Logic.Relation

namespace GeodeticClique
variable {V : Type*}

def InInterval (d : V → V → Nat) (x z a : V) : Prop :=
  d x a + d a z = d x z

-- Consequence of unique shortest paths: any two vertices on a fixed
-- shortest path are comparable in its order from x.
def IntervalChain (d : V → V → Nat) : Prop :=
  ∀ x z a b, InInterval d x z a → InInterval d x z b →
    InInterval d x b a ∨ InInterval d x a b

def CliqueMetric (d : V → V → Nat) (S : V → Prop) : Prop :=
  ∀ p q, S p → S q → p ≠ q → d p q = 1

def Nearest (d : V → V → Nat) (S : V → Prop) (x p : V) : Prop :=
  S p ∧ ∀ r, S r → d x p ≤ d x r

def Equidistant (d : V → V → Nat) (S : V → Prop) (x : V) : Prop :=
  ∀ p q, S p → S q → d x p = d x q

variable (d : V → V → Nat) (S : V → Prop)
variable (tri : ∀ x y z, d x z ≤ d x y + d y z)
variable (symm : ∀ x y, d x y = d y x)
variable (hc : IntervalChain d) (hS : CliqueMetric d S)

-- Two distinct nearest vertices force all clique vertices to be nearest.
include tri hc hS in
theorem two_nearest_all {x p q : V} (hp : Nearest d S x p)
    (hq : Nearest d S x q) (hpq : p ≠ q) : Equidistant d S x := by
  have he : d x p = d x q := Nat.le_antisymm (hp.2 q hq.1) (hq.2 p hp.1)
  have hall (r : V) (hr : S r) : d x r = d x p := by
    by_contra hn
    have hpr : p ≠ r := by intro h; subst r; exact hn rfl
    have hqr : q ≠ r := by intro h; subst r; exact hn he.symm
    have h1 := hS p r hp.1 hr hpr
    have h2 := hS q r hq.1 hr hqr
    have ht := tri x p r
    have hm := hp.2 r hr
    have hlen : d x r = d x p + 1 := by omega
    have ha : InInterval d x r p := by unfold InInterval; omega
    have hb : InInterval d x r q := by unfold InInterval; omega
    have hpq1 := hS p q hp.1 hq.1 hpq
    have hqp1 := hS q p hq.1 hp.1 hpq.symm
    rcases hc x r p q ha hb with h | h <;> unfold InInterval at h <;> omega
  intro a b ha hb
  exact (hall a ha).trans (hall b hb).symm

-- Adjacent exterior vertices with unique nearest clique points share a gate.
include tri symm hc hS in
theorem adjacent_unique_gate {x y p q : V}
    (hxy : d x y = 1) (hpos : 0 < d x p)
    (hp : Nearest d S x p) (hq : Nearest d S y q)
    (hpu : ∀ r, Nearest d S x r → r = p)
    (hqu : ∀ r, Nearest d S y r → r = q) : p = q := by
  by_contra hne
  have h1 := hS p q hp.1 hq.1 hne
  have h2 := hS q p hq.1 hp.1 (fun h => hne h.symm)
  have hxlt : d x p < d x q := by
    have hl := hp.2 q hq.1
    by_contra hn
    have he : d x q = d x p := by omega
    have hnear : Nearest d S x q := ⟨hq.1, by intro r hr; rw [he]; exact hp.2 r hr⟩
    exact hne (hpu q hnear).symm
  have hylt : d y q < d y p := by
    have hl := hq.2 p hp.1
    by_contra hn
    have he : d y p = d y q := by omega
    have hnear : Nearest d S y p := ⟨hp.1, by intro r hr; rw [he]; exact hq.2 r hr⟩
    exact hne (hqu p hnear)
  have hxup := tri x p q
  have hyup := tri y q p
  have hxq : d x q = d x p + 1 := by omega
  have hyp : d y p = d y q + 1 := by omega
  have hrev : d y x = 1 := by rw [symm y x, hxy]
  have hxp := tri y x p
  have hyq := tri x y q
  have hab : d x p = d y q := by omega
  have hpy := symm p y
  have ha : InInterval d x q p := by unfold InInterval; omega
  have hb : InInterval d x q y := by unfold InInterval; omega
  rcases hc x q p y ha hb with h | h <;> unfold InInterval at h <;> omega

-- Two equidistant vertices separated by a nontrivial clique cannot have
-- even one shortest crossing: every point of the clique would lie on it.
include symm hc hS in
theorem no_two_equidistant_cross {x y p q r : V}
    (hx : Equidistant d S x) (hy : Equidistant d S y)
    (hp : S p) (hq : S q) (hr : S r) (hpq : p ≠ q)
    (hcross : InInterval d x y r) : False := by
  have hxp := hx p r hp hr
  have hxq := hx q r hq hr
  have hyp := hy p r hp hr
  have hyq := hy q r hq hr
  have hpy := symm p y
  have hqy := symm q y
  have hry := symm r y
  have h1 := hS p q hp hq hpq
  have h2 := hS q p hq hp hpq.symm
  unfold InInterval at hcross
  have ha : InInterval d x y p := by unfold InInterval; omega
  have hb : InInterval d x y q := by unfold InInterval; omega
  rcases hc x y p q ha hb with h | h <;> unfold InInterval at h <;> omega
end GeodeticClique