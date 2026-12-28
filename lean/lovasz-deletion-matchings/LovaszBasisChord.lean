/-
UNCOMPILED candidate: direct chord proof of the single-colored core bound.
He, arXiv:2612.41226v1, Lemma 2.3; alternative avoids triangle contraction.
Only coordinate arithmetic on a finite spanning path; no graph enumeration.
The four coordinate hypotheses must be derived from native matching
uniqueness (see LovaszBasisAlternation), not assumed for arbitrary graphs.
-/
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Find

namespace LovaszMin.BasisCatalog

/-- Coordinates of one matching on [0,n), with precisely one fixed point t.
Outside [0,n) its arbitrary total extension is never used.  The last three
fields are the exact alternating-cycle obstructions in a path order. -/
structure ChordOrder (n t : ℕ) (p : ℕ → ℕ) : Prop where
  hole : t < n
  bounded : ∀ x, x < n → p x < n
  involution : ∀ x, x < n → p (p x) = x
  fixed : ∀ x, x < n → (p x = x ↔ x = t)
  parity : ∀ a c, a < c → c < n → p a = c → a % 2 = c % 2
  crossing : ∀ a b c d, a < b → b < c → c < d → d < n →
      p a = c → p b = d → a % 2 = b % 2
  noNestedFour : ∀ a c, a + 1 < c → c + 1 < n →
      p a = c + 1 → p (a + 1) = c → False

namespace ChordOrder

variable {n t : ℕ} {p : ℕ → ℕ} (h : ChordOrder n t p)
include h

theorem mate_injective {x y : ℕ} (hx : x < n) (hy : y < n)
    (he : p x = p y) : x = y := by
  rw [←h.involution x hx, ←h.involution y hy, he]

theorem hole_fixed : p t = t := (h.fixed t h.hole).mpr rfl

/-- An entire chord strictly to one side of the hole is impossible.
Within its interval, take a minimum-length chord. Its first internal
vertex has an opposite-parity mate; the crossing rule confines that
mate to the strict interior, giving a shorter chord.  This argument
applies to EVERY chord, not only a globally shortest one. -/
theorem every_chord_straddles {l r : ℕ} (hlr : l < r) (hr : r < n)
    (hpr : p l = r) : l < t ∧ t < r := by
  classical
  have hlt : l ≠ t := by
    intro he
    subst l
    rw [h.hole_fixed] at hpr
    omega
  have hrt : r ≠ t := by
    intro he
    have he' := h.involution l (by omega)
    rw [hpr,he,h.hole_fixed] at he'
    omega
  by_contra hnt
  have hout : t < l ∨ r < t := by omega
  let P : ℕ → Prop := fun k => ∃ a c, l ≤ a ∧ a < c ∧ c ≤ r ∧
    p a = c ∧ c-a=k
  have hex : ∃ k, P k := ⟨r-l,l,r,le_rfl,hlr,le_rfl,hpr,rfl⟩
  obtain ⟨a,c,hla,hac,hcr,hpa,hk⟩ := Nat.find_spec hex
  have hd (x y : ℕ) (hxl : l ≤ x) (hxy : x < y) (hyr : y ≤ r)
      (hpx : p x = y) : Nat.find hex ≤ y-x :=
    Nat.find_min' hex ⟨x,y,hxl,hxy,hyr,hpx,rfl⟩
  have han : a<n := by omega
  have hcn : c<n := by omega
  have hpar := h.parity a c hac hcn hpa
  let b := a+1
  have hab : a<b := by omega
  have hbc : b<c := by omega
  have hbn : b<n := by omega
  let z := p b
  have hzn : z<n := h.bounded b hbn
  have hzb : p z=b := h.involution b hbn
  have hca : p c=a := by simpa [hpa] using h.involution a han
  have hz_ne_b : z≠b := by
    intro hz
    have hbt : b=t := (h.fixed b hbn).mp hz
    omega
  have hz_ne_a : z≠a := by
    intro hz
    rw [hz,hpa] at hzb
    omega
  have hz_ne_c : z≠c := by
    intro hz
    rw [hz,hca] at hzb
    omega
  have hbpar : b%2 ≠ a%2 := by omega
  have hzl : a<z := by
    by_contra hz
    have hz' : z<a := by omega
    have hzbpar := h.parity z b (by omega) hbn hzb
    have hcross := h.crossing z a b c hz' hab hbc hcn hzb hpa
    omega
  have hzr : z<c := by
    by_contra hz
    have hz' : c<z := by omega
    have hcross := h.crossing a b c z hab hbc hz' hzn hpa rfl
    omega
  rcases lt_or_gt_of_ne hz_ne_b with hz | hz
  · have hmin := hd z b (by omega) hz (by omega) hzb
    omega
  · have hmin := hd b z (by omega) hz (by omega) rfl
    omega

theorem left_mates_right {x : ℕ} (hx : x<t) : t<p x := by
  have hxn : x<n := by have := h.hole; omega
  have hpxn := h.bounded x hxn
  have hne : p x ≠ x := fun he => (Nat.ne_of_lt hx) ((h.fixed x hxn).mp he)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hstr := h.every_chord_straddles hlt hxn (h.involution x hxn)
    omega
  · exact (h.every_chord_straddles hgt hpxn rfl).2

theorem right_mates_left {x : ℕ} (hxt : t<x) (hxn : x<n) : p x<t := by
  have hpxn := h.bounded x hxn
  have hne : p x ≠ x := fun he => (Nat.ne_of_gt hxt) ((h.fixed x hxn).mp he)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact (h.every_chord_straddles hlt hxn (h.involution x hxn)).1
  · have hstr := h.every_chord_straddles hgt hpxn rfl
    omega

/-- Consecutive left endpoints have opposite parity, so their right
endpoints must be in strictly descending order.  All right endpoints
are >t, hence they cannot coincide with any left endpoint. -/
theorem adjacent_descends {x : ℕ} (hx : x+1<t) : p (x+1)<p x := by
  have h0 := h.left_mates_right (show x<t by omega)
  have h1 := h.left_mates_right hx
  have hxn : x<n := by have := h.hole; omega
  have hyn : x+1<n := by have := h.hole; omega
  have hneq : p x≠p (x+1) := by
    intro he
    have := h.mate_injective hxn hyn he
    omega
  by_contra hc
  have hinc : p x<p (x+1) := by omega
  have hpar := h.crossing x (x+1) (p x) (p (x+1))
    (by omega) (by omega) hinc (h.bounded _ hyn) rfl rfl
  omega

theorem left_strict_anti {x y : ℕ} (hxy : x<y) (hy : y<t) :
    p y<p x := by
  induction y with
  | zero => omega
  | succ y ih =>
    by_cases hxe : x=y
    · subst x
      exact h.adjacent_descends hy
    · have hstep : p (y+1)<p y := h.adjacent_descends hy
      have hprev := ih (by omega) (by omega)
      omega

/-- Two right endpoints of adjacent left points are also adjacent:
there can be no intervening right point, because its inverse would be
strictly between consecutive left indices. -/
theorem adjacent_mates_adjacent {x : ℕ} (hx : x+1<t) :
    p x=p (x+1)+1 := by
  have hdesc := h.adjacent_descends hx
  by_contra hne
  let z := p (x+1)+1
  have hz0 : p (x+1)<z := by omega
  have hz1 : z<p x := by omega
  have hxn : x<n := by have := h.hole; omega
  have hzn : z<n := lt_trans hz1 (h.bounded x hxn)
  have hzt : t<z := by have := h.left_mates_right hx; omega
  let w := p z
  have hwt : w<t := h.right_mates_left hzt hzn
  have hwz : p w=z := h.involution z hzn
  have hwx : w≠x := by
    intro he
    rw [he] at hwz
    omega
  have hwy : w≠x+1 := by
    intro he
    rw [he] at hwz
    omega
  rcases lt_or_gt_of_ne hwx with hw | hw
  · have hanti := h.left_strict_anti hw (show x<t by omega)
    rw [hwz] at hanti
    omega
  · have hw' : x+1<w := by omega
    have hanti := h.left_strict_anti hw' hwt
    rw [hwz] at hanti
    omega

theorem hole_le_one : t≤1 := by
  by_contra hgt
  have hpair := h.adjacent_mates_adjacent (x:=0) (by omega)
  change p 0=p 1+1 at hpair
  have hright := h.left_mates_right (x:=1) (by omega)
  have hbound := h.bounded 0 (show 0<n by have := h.hole; omega)
  exact h.noNestedFour 0 (p 1) (by omega) (by omega) hpair rfl

theorem order_eq_one_or_three : n=1 ∨ n=3 := by
  have ht := h.hole_le_one
  rcases Nat.eq_zero_or_pos t with hz | hp
  · subst t
    have hn : n≤1 := by
      by_contra hgt
      have hbad := h.right_mates_left (x:=1) (by omega) (by omega)
      omega
    exact Or.inl (by have := h.hole; omega)
  · have ht' : t=1 := by omega
    subst t
    have hn : 3≤n := by
      have hright := h.left_mates_right (x:=0) (by omega)
      have hbound := h.bounded 0 (show 0<n by have := h.hole; omega)
      omega
    have hupper : n≤3 := by
      by_contra htall
      have h2 := h.right_mates_left (x:=2) (by omega) (by omega)
      have h3 := h.right_mates_left (x:=3) (by omega) (by omega)
      have hei : p 2=p 3 := by omega
      have hbad := h.mate_injective (x:=2) (y:=3) (by omega) (by omega) hei
      omega
    exact Or.inr (by omega)

end ChordOrder

#print axioms ChordOrder.every_chord_straddles
#print axioms ChordOrder.adjacent_descends
#print axioms ChordOrder.adjacent_mates_adjacent
#print axioms ChordOrder.order_eq_one_or_three

end LovaszMin.BasisCatalog
