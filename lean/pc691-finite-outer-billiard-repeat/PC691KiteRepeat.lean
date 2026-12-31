/- UNCOMPILED exact real kite family; no rational approximation. -/
import PC691RepeatMargin

noncomputable section
namespace PC691
def leftV : Point := (-1,0)
def rightV (A : ℝ) : Point := (A,0)
def topV : Point := (0,1)
def bottomV : Point := (0,-1)
def kite (A : ℝ) : Set Point :=
  {w | w=leftV ∨ w=rightV A ∨ w=topV ∨ w=bottomV}
def kitePair (A X Y : ℝ) : Prop :=
  Supports (kite A) topV (X,Y) ∧
    Supports (kite A) bottomV (reflect topV (X,Y))

theorem kitePair_iff {A X Y : ℝ} (hA : 0<A) (hA1 : A<1) :
    kitePair A X Y ↔ 3-X<Y ∧ Y<X+1 := by
  have hLT : leftV≠topV := by simp [leftV,topV]
  have hLB : leftV≠bottomV := by simp [leftV,bottomV]
  have hL : leftV∈kite A := by exact Or.inl rfl
  constructor
  · intro h
    have h₁ := h.1.2 leftV hL hLT
    have h₂ := h.2.2 leftV hL hLB
    simp only [margin,det,subP,leftV,topV,bottomV,reflect] at h₁ h₂
    constructor <;> linarith
  · rintro ⟨hylo,hyhi⟩
    have hx : 0<X := by linarith
    have hpos := mul_pos (sub_pos.mpr hA1) hx
    have hR₁ : 0<X+A*(Y-1) := by
      have hmul := mul_pos hA (show 0<Y-(3-X) by linarith)
      nlinarith
    have hR₂ : 0<X+A*(3-Y) := by
      have hmul := mul_pos hA (show 0<X+1-Y by linarith)
      nlinarith
    refine ⟨⟨Or.inr (Or.inr (Or.inl rfl)),?_⟩,⟨Or.inr (Or.inr (Or.inr rfl)),?_⟩⟩
    · intro w hw hne
      rcases hw with hw|hw|hw|hw
      · subst w; simp only [margin,det,subP,topV,leftV]; linarith
      · subst w; simp only [margin,det,subP,topV,rightV]; linarith
      · exact False.elim (hne hw)
      · subst w; simp only [margin,det,subP,topV,bottomV]; linarith
    · intro w hw hne
      rcases hw with hw|hw|hw|hw
      · subst w; simp only [margin,det,subP,bottomV,leftV,reflect,topV]; linarith
      · subst w; simp only [margin,det,subP,bottomV,rightV,reflect,topV]; linarith
      · subst w; simp only [margin,det,subP,bottomV,topV,reflect]; linarith
      · exact False.elim (hne hw)

theorem kite_pair_step (X Y : ℝ) :
    reflect bottomV (reflect topV (X,Y))=(X,Y-4) := by
  apply Prod.ext <;> simp [reflect,topV,bottomV] <;> ring

theorem kite_repetition_exact {A : ℝ} (hA : 0<A) (hA1 : A<1)
    (N r : ℕ) :
    kitePair A (2*(N:ℝ)+1) (2*(N:ℝ)-4*(r:ℝ)) ↔ r<N := by
  rw [kitePair_iff hA hA1]
  constructor
  · rintro ⟨hl,hu⟩
    by_contra hn
    have h : (N:ℝ)≤r := by exact_mod_cast Nat.le_of_not_gt hn
    linarith
  · intro hr
    have h : (r:ℝ)+1≤N := by exact_mod_cast Nat.succ_le_iff.mpr hr
    have h0 : 0≤(r:ℝ) := by exact_mod_cast Nat.zero_le r
    constructor <;> linarith

example {A : ℝ} (hA : 0<A) (hA1 : A<1) : kitePair A 3 2 := by
  rw [kitePair_iff hA hA1]; constructor <;> linarith
example {A : ℝ} (hA : 0<A) (hA1 : A<1) : ¬kitePair A 3 (-2) := by
  rw [kitePair_iff hA hA1]; norm_num
#print axioms supports_unique
#print axioms node_step
#print axioms node_wrap
#print axioms endpoint_blocks_iff
#print axioms nat_endpoint_blocks_iff
#print axioms mass_drift
#print axioms repetition_bound
#print axioms kitePair_iff
#print axioms kite_pair_step
#print axioms kite_repetition_exact
end PC691

end
