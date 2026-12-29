import ProfileOuterNoCutoff
open scoped BigOperators
namespace SparsePartition.RealPower
noncomputable section

/-- Finite relabeling with a fixed fill value, used for full pure slots
and for empty padding; there is no new optimization representation. -/
def slotLift {k r t : ℕ} (u : ℕ) (e : Fin k ≃ Fin r ⊕ Fin t) (y : Fin t→ℕ) :
    Fin k→ℕ := Sum.elim (fun _=>u) y ∘ e

lemma slotLift_sum {k r t u : ℕ} (e : Fin k ≃ Fin r ⊕ Fin t) (y : Fin t→ℕ) :
    (∑ i,slotLift u e y i)=r*u+∑ i,y i := by
  change (∑ i,Sum.elim (fun _=>u) y (e i))=_
  rw [e.sum_comp (Sum.elim (fun _=>u) y)]
  simp [Fintype.sum_sum_type,nsmul_eq_mul]

lemma slotLift_cost {k r t m u : ℕ} {p : ℝ}
    (e : Fin k ≃ Fin r ⊕ Fin t) (y : Fin t→ℕ) :
    cost m p (slotLift u e y)=(r:ℝ)*F m p u+cost m p y := by
  let w : Fin r ⊕ Fin t→ℕ := Sum.elim (fun _=>u) y
  change (∑ i,F m p (w (e i)))=_
  rw [e.sum_comp (fun j=>F m p (w j))]
  simp [w,Fintype.sum_sum_type,cost,nsmul_eq_mul]

lemma slotLift_feasible {k r t m u b : ℕ}
    (e : Fin k ≃ Fin r ⊕ Fin t) (hu : u≤m) {y : Fin t→ℕ} (hy : feasible m b y) :
    feasible m (r*u+b) (slotLift u e y) := by
  refine ⟨?_,?_⟩
  · intro i
    change Sum.elim (fun _=>u) y (e i)≤m
    cases h : e i with
    | inl i => exact hu
    | inr j => exact hy.1 j
  · rw [slotLift_sum e y,hy.2]

lemma slotLift_residual_feasible {k r t m u b : ℕ}
    (e : Fin k ≃ Fin r ⊕ Fin t) {y : Fin t→ℕ}
    (hx : feasible m (r*u+b) (slotLift u e y)) : feasible m b y := by
  refine ⟨?_,?_⟩
  · intro i
    have H := hx.1 (e.symm (.inr i))
    simpa [slotLift] using H
  · have H := hx.2
    rw [slotLift_sum e y] at H
    omega

def slotEquiv {k r t : ℕ} (h : r+t=k) : Fin k ≃ Fin r ⊕ Fin t :=
  Fintype.equivOfCardEq (by simp [←h])

lemma ordinary_restrict_pure {k r t m b : ℕ} {p : ℝ}
    (hp : 1≤p) (e : Fin k ≃ Fin r ⊕ Fin t) {y : Fin t→ℕ}
    (hx : costOnlyMinimal m (r*m+b) p (slotLift m e y)) :
    costOnlyMinimal m b p y := by
  refine ⟨slotLift_residual_feasible e hx.1,?_⟩
  intro z hz
  have H := hx.2 (slotLift m e z) (slotLift_feasible e le_rfl hz)
  simpa only [slotLift_cost,full_cost m hp,mul_zero,zero_add] using H

/-- Extract the actual full and residual positions from any ordinary low
orientation. The restricted family minimizes among ALL feasible residual
vectors, not just those that still satisfy the low-form predicate. -/
theorem ordinary_low_split {k r t m b : ℕ} {p : ℝ} {x : Fin k→ℕ}
    (hm : 0<m) (hp : 1≤p) (hb : b<m) (hk : r+t=k)
    (hx : costOnlyMinimal m (r*m+b) p x) (hl : lowForm m x) :
    ∃ e : Fin k ≃ Fin r ⊕ Fin t, ∃ y : Fin t→ℕ,
      x=slotLift m e y ∧ costOnlyMinimal m b p y ∧ (∀ i,2*y i≤m) := by
  classical
  let A := {i : Fin k // x i=m}
  let B := {i : Fin k // x i≠m}
  let s : A ⊕ B ≃ Fin k := Equiv.sumCompl (fun i=>x i=m)
  have hdiv : (r*m+b)/m=r := div_exact hm hb rfl
  have hcount := costOnly_full_count hm hp hx hl
  rw [hdiv] at hcount
  have hC : (lowSet m x).card=t := by
    have hh : (lowSet m x).card≤k := by simpa using Finset.card_le_univ (lowSet m x)
    omega
  have hcB : Fintype.card B=t := by
    dsimp [B]
    rw [Fintype.card_subtype]
    exact hC
  have hcA : Fintype.card A=r := by
    have H := Fintype.card_congr s
    simp only [Fintype.card_sum,Fintype.card_fin,hcB] at H
    omega
  let eA : A ≃ Fin r := Fintype.equivOfCardEq (by simpa using hcA)
  let eB : B ≃ Fin t := Fintype.equivOfCardEq (by simpa using hcB)
  let e : Fin k ≃ Fin r ⊕ Fin t := s.symm.trans (Equiv.sumCongr eA eB)
  let y : Fin t→ℕ := fun i=>x (eB.symm i).val
  have heq : x=slotLift m e y := by
    funext i
    by_cases H : x i=m
    · have hs : s.symm i=Sum.inl ⟨i,H⟩ := by
        dsimp [s,Equiv.sumCompl]; simp [H]
      change x i=Sum.elim (fun _=>m) y ((Equiv.sumCongr eA eB) (s.symm i))
      rw [hs]; simp [H]
    · have hs : s.symm i=Sum.inr ⟨i,H⟩ := by
        dsimp [s,Equiv.sumCompl]; simp [H]
      change x i=Sum.elim (fun _=>m) y ((Equiv.sumCongr eA eB) (s.symm i))
      rw [hs]; simp [y]
  refine ⟨e,y,heq,ordinary_restrict_pure hp e (heq ▸ hx),?_⟩
  intro i
  exact (hl (eB.symm i).val).resolve_left (eB.symm i).property

/-- A genuine ordinary low residual cannot carry the larger complementary
mass if the opposite orientation has enough slots to contain its trimmed
vector. This removes the otherwise exceptional two-slot large branch
without assuming a two-slot outer formula. -/
theorem ordinary_low_mass_le_half_of_capacity {k r t m b : ℕ} {p : ℝ} {x : Fin k→ℕ}
    (hm : 0<m) (hp : 1≤p) (hb : b<m) (ht : 0<t) (hk : r+t=k)
    (hcap : t≤r+1) (hx : costOnlyMinimal m (r*m+b) p x) (hl : lowForm m x) :
    2*b≤m := by
  by_contra! hbig
  obtain ⟨e,y,heq,hy,hly⟩ := ordinary_low_split hm hp hb hk hx hl
  obtain ⟨w,hw,hlt⟩ := outer_trim_cost_strict hp hy.1 hly (show m-b<b by omega)
  let e0 : Fin (r+1) ≃ Fin (r+1-t) ⊕ Fin t := slotEquiv (by omega)
  let w0 := slotLift 0 e0 w
  have hw0 : feasible m (m-b) w0 := by
    simpa [w0] using slotLift_feasible e0 (Nat.zero_le m) hw
  let e1 : Fin k ≃ Fin (t-1) ⊕ Fin (r+1) := slotEquiv (by omega)
  let z := slotLift m e1 w0
  have hz := slotLift_feasible e1 (le_rfl : m≤m) hw0
  have hmass : (t-1)*m+(m-b)=k*m-(r*m+b) := by
    rw [←hk,Nat.add_mul,Nat.sub_mul]
    have H : m≤t*m := by simpa using Nat.mul_le_mul_right m ht
    omega
  have hz' : feasible m (k*m-(r*m+b)) z := by
    simpa [z,hmass] using hz
  have hz'' := complement_feasible hz'
  have ha : r*m+b≤k*m := by simpa using feasible_card hx.1
  rw [Fintype.card_fin,show k*m-(k*m-(r*m+b))=r*m+b by omega] at hz''
  have H := hx.2 _ hz''
  rw [cost_complement hz'.1,heq,slotLift_cost,full_cost m hp,mul_zero,zero_add] at H
  dsimp [z,w0] at H
  simp only [slotLift_cost,full_cost m hp,Nat.cast_zero,zero_cost hp,mul_zero,zero_add] at H
  exact (not_lt_of_ge H) hlt

#print axioms slotLift_sum
#print axioms slotLift_cost
#print axioms slotLift_feasible
#print axioms slotLift_residual_feasible
#print axioms ordinary_restrict_pure
#print axioms ordinary_low_split
#print axioms ordinary_low_mass_le_half_of_capacity
end
end SparsePartition.RealPower
