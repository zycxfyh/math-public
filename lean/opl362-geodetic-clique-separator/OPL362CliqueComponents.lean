-- UNCOMPILED: component attachment consequence, consuming metric lemmas.
import OPL362CliqueMetric

namespace GeodeticClique
variable {V : Type*}
variable (d : V → V → Nat) (S C : V → Prop)
variable (tri : ∀ x y z, d x z ≤ d x y + d y z)
variable (symm : ∀ x y, d x y = d y x)
variable (hc : IntervalChain d) (hS : CliqueMetric d S)

def ExteriorStep (d : V → V → Nat) (C : V → Prop) (x y : V) : Prop :=
  C x ∧ C y ∧ d x y = 1

-- A component touching a clique in two different vertices must contain
-- a vertex equidistant from every clique vertex.
include tri symm hc hS in
theorem component_equidistant
    (hnear : ∀ x, C x → ∃ p, Nearest d S x p)
    (hpos : ∀ x p, C x → S p → 0 < d x p)
    (hconn : ∀ x y, C x → C y → Relation.ReflTransGen (ExteriorStep d C) x y)
    {x y p q : V} (hx : C x) (hy : C y) (hp : S p) (hq : S q)
    (hpq : p ≠ q) (hxp : d x p = 1) (hyq : d y q = 1) :
    ∃ z, C z ∧ Equidistant d S z := by
  by_contra h
  have uniq {z a b : V} (hz : C z) (ha : Nearest d S z a)
      (hb : Nearest d S z b) : a = b := by
    by_contra hab
    exact h ⟨z, hz, two_nearest_all d S tri hc hS ha hb hab⟩
  have hpx : Nearest d S x p := by
    refine ⟨hp, ?_⟩
    intro r hr
    have := hpos x r hx hr
    omega
  have hqy : Nearest d S y q := by
    refine ⟨hq, ?_⟩
    intro r hr
    have := hpos y r hy hr
    omega
  have prop {z : V} (path : Relation.ReflTransGen (ExteriorStep d C) x z) :
      ∀ r, Nearest d S z r → p = r := by
    induction path with
    | refl =>
      intro r hr
      exact uniq hx hpx hr
    | tail path step ih =>
      intro r hr
      rcases step with ⟨hu,hv,hadj⟩
      obtain ⟨s,hs⟩ := hnear _ hu
      have he := ih s hs
      have hsr := adjacent_unique_gate d S tri symm hc hS hadj
        (hpos _ _ hu hs.1) hs hr
        (fun t ht => uniq hu ht hs) (fun t ht => uniq hv ht hr)
      exact he.trans hsr
  exact hpq (prop (hconn x y hx hy) q hqy)

end GeodeticClique
