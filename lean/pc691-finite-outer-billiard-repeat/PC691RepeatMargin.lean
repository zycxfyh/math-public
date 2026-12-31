/- UNCOMPILED finite exact outer-billiard support certificate. -/
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

noncomputable section
namespace PC691
open scoped BigOperators
abbrev Point := ℝ × ℝ
def addP (p q : Point) : Point := (p.1+q.1,p.2+q.2)
def subP (p q : Point) : Point := (p.1-q.1,p.2-q.2)
def scaleP (r : ℝ) (p : Point) : Point := (r*p.1,r*p.2)
def reflect (a x : Point) : Point := (2*a.1-x.1,2*a.2-x.2)
def det (p q : Point) : ℝ := p.1*q.2-p.2*q.1
def margin (a x w : Point) : ℝ := det (subP a x) (subP w a)
def Supports (P : Set Point) (a x : Point) : Prop :=
  a ∈ P ∧ ∀ w ∈ P, w ≠ a → 0 < margin a x w

theorem supports_unique {P : Set Point} {a b x : Point}
    (ha : Supports P a x) (hb : Supports P b x) : a=b := by
  by_contra h
  have h1 := ha.2 b hb.1 (fun he => h he.symm)
  have h2 := hb.2 a ha.1 h
  have he : margin a x b = - margin b x a := by
    simp only [margin,det,subP]; ring
  linarith

theorem support_margin_nonneg {P : Set Point} {a x w : Point}
    (h : Supports P a x) (hw : w∈P) : 0≤margin a x w := by
  by_cases he : w=a
  · subst w; simp [margin,det,subP]
  · exact (h.2 w hw he).le

def wordPrefix (a b : ℕ → Point) (k : ℕ) : Point :=
  (∑ i ∈ Finset.range k, 2*((b i).1-(a i).1),
   ∑ i ∈ Finset.range k, 2*((b i).2-(a i).2))

def node (a b : ℕ → Point) (k : ℕ) (x : Point) (i : ℕ) (r : ℝ) : Point :=
  addP (addP x (wordPrefix a b i)) (scaleP r (wordPrefix a b k))

def BlockOK (P : Set Point) (a b : ℕ → Point) (k : ℕ) (x : Point) (r : ℝ) : Prop :=
  ∀ i<k, Supports P (a i) (node a b k x i r) ∧
    Supports P (b i) (reflect (a i) (node a b k x i r))

theorem node_step (a b : ℕ → Point) (k : ℕ) (x : Point) (i : ℕ) (r : ℝ) :
    reflect (b i) (reflect (a i) (node a b k x i r)) = node a b k x (i+1) r := by
  apply Prod.ext <;> simp [reflect,node,addP,scaleP,wordPrefix,Finset.sum_range_succ] <;> ring

theorem node_wrap (a b : ℕ → Point) (k : ℕ) (x : Point) (r : ℝ) :
    node a b k x k r = node a b k x 0 (r+1) := by
  apply Prod.ext <;> simp [node,addP,scaleP,wordPrefix] <;> ring

theorem even_margin (a b : ℕ → Point) (k : ℕ) (x w : Point) (i : ℕ) (r : ℝ) :
    margin (a i) (node a b k x i r) w =
      margin (a i) (node a b k x i 0) w-r*det (wordPrefix a b k) (subP w (a i)) := by
  simp only [margin,node,addP,scaleP,det,subP]; ring

theorem odd_margin (a b : ℕ → Point) (k : ℕ) (x w : Point) (i : ℕ) (r : ℝ) :
    margin (b i) (reflect (a i) (node a b k x i r)) w =
      margin (b i) (reflect (a i) (node a b k x i 0)) w+
        r*det (wordPrefix a b k) (subP w (b i)) := by
  simp only [margin,node,reflect,addP,scaleP,det,subP]; ring

theorem affine_pos_between {u c R r : ℝ} (hr : 0≤r) (hR : r≤R)
    (h0 : 0<u) (h1 : 0<u+R*c) : 0<u+r*c := by
  by_cases hc : 0≤c
  · have h := mul_nonneg hr hc
    linarith
  · have h := mul_nonneg (sub_nonneg.mpr hR) (neg_nonneg.mpr (le_of_not_ge hc))
    nlinarith

theorem endpoint_blocks_iff (P : Set Point) (a b : ℕ → Point) (k : ℕ) (x : Point)
    (R : ℝ) (hR : 0≤R) :
    (∀ r : ℝ, 0≤r → r≤R → BlockOK P a b k x r) ↔
      BlockOK P a b k x 0 ∧ BlockOK P a b k x R := by
  constructor
  · intro h; exact ⟨h 0 le_rfl hR,h R hR le_rfl⟩
  · rintro ⟨h0,h1⟩ r hr hrR i hi
    refine ⟨⟨(h0 i hi).1.1,?_⟩,⟨(h0 i hi).2.1,?_⟩⟩
    · intro w hw hne
      have ha := (h0 i hi).1.2 w hw hne
      have hb := (h1 i hi).1.2 w hw hne
      rw [even_margin] at hb ⊢
      have hs : 0 < margin (a i) (node a b k x i 0) w +
          R * (-det (wordPrefix a b k) (subP w (a i))) := by rw [mul_neg]; linarith
      have h := affine_pos_between hr hrR ha hs
      rw [mul_neg] at h
      linarith
    · intro w hw hne
      have ha := (h0 i hi).2.2 w hw hne
      have hb := (h1 i hi).2.2 w hw hne
      rw [odd_margin] at hb ⊢
      exact affine_pos_between hr hrR ha hb

theorem nat_endpoint_blocks_iff (P : Set Point) (a b : ℕ → Point) (k : ℕ) (x : Point)
    (R : ℕ) :
    (∀ r : ℕ, r≤R → BlockOK P a b k x (r:ℝ)) ↔
      BlockOK P a b k x 0 ∧ BlockOK P a b k x (R:ℝ) := by
  constructor
  · intro h; exact ⟨by simpa using h 0 (Nat.zero_le R),h R le_rfl⟩
  · intro h r hr
    exact (endpoint_blocks_iff P a b k x (R:ℝ) (by exact_mod_cast Nat.zero_le R)).mpr h
      (r:ℝ) (by exact_mod_cast Nat.zero_le r) (by exact_mod_cast hr)

def mass (a b : ℕ → Point) (k : ℕ) (x Wp Wm : Point) (r : ℝ) : ℝ :=
  ∑ i ∈ Finset.range k, (margin (a i) (node a b k x i r) Wp +
    margin (b i) (reflect (a i) (node a b k x i r)) Wm)

theorem trace_drift_zero (a b : ℕ → Point) (k : ℕ) :
    (∑ i ∈ Finset.range k, det (wordPrefix a b k) (subP (a i) (b i)))=0 := by
  let D := wordPrefix a b k
  have h₁ : D.1 = -2*(∑ i ∈ Finset.range k, ((a i).1-(b i).1)) := by
    dsimp [D,wordPrefix]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi; ring
  have h₂ : D.2 = -2*(∑ i ∈ Finset.range k, ((a i).2-(b i).2)) := by
    dsimp [D,wordPrefix]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi; ring
  change (∑ i ∈ Finset.range k, det D (subP (a i) (b i)))=0
  simp only [det,subP]
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum]
  rw [h₁,h₂]
  ring
  
theorem mass_drift (a b : ℕ → Point) (k : ℕ) (x Wp Wm : Point) (r : ℝ) :
    mass a b k x Wp Wm r = mass a b k x Wp Wm 0 -
      r*(k:ℝ)*det (wordPrefix a b k) (subP Wp Wm) := by
  let D := wordPrefix a b k
  have hterm (i : ℕ) :
      margin (a i) (node a b k x i r) Wp +
          margin (b i) (reflect (a i) (node a b k x i r)) Wm =
      (margin (a i) (node a b k x i 0) Wp +
          margin (b i) (reflect (a i) (node a b k x i 0)) Wm) +
       r*(det D (subP (a i) (b i))-det D (subP Wp Wm)) := by
    rw [even_margin,odd_margin]
    simp only [D,det,subP]; ring
  unfold mass
  simp_rw [hterm]
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_sub_distrib]
  have hz : (∑ i ∈ Finset.range k, det D (subP (a i) (b i)))=0 := trace_drift_zero a b k
  rw [hz]
  simp [D] <;> ring

theorem mass_nonneg (P : Set Point) (a b : ℕ → Point) (k : ℕ)
    (x Wp Wm : Point) (r : ℝ) (hp : Wp∈P) (hm : Wm∈P) (h : BlockOK P a b k x r) :
    0≤mass a b k x Wp Wm r := by
  unfold mass
  apply Finset.sum_nonneg
  intro i hi
  have h' := h i (Finset.mem_range.mp hi)
  exact add_nonneg (support_margin_nonneg h'.1 hp) (support_margin_nonneg h'.2 hm)

theorem repetition_bound (P : Set Point) (a b : ℕ → Point) (k : ℕ)
    (x Wp Wm : Point) (r : ℝ) (hp : Wp∈P) (hm : Wm∈P) (h : BlockOK P a b k x r) :
    r*(k:ℝ)*det (wordPrefix a b k) (subP Wp Wm) ≤ mass a b k x Wp Wm 0 := by
  have hn := mass_nonneg P a b k x Wp Wm r hp hm h
  rw [mass_drift] at hn
  linarith

end PC691

end
