/- P028 strengthening and negative controls. Uncompiled source candidate.
   These claims are not needed to refute Problem 9.2, but show that the
   counterexample is genuinely non-finitely-presented and faithful. -/
import IMM28Localization
set_option autoImplicit false
namespace IMM28
noncomputable section
variable (k : Type) [Field k]

theorem finite_uniform_zero (s : Finset (V k)) (h : ∀ z∈s, z∈K k) :
    ∃ N : ℕ, ∀ z∈s, ∀ n≥N, coord k z.1 n=0 ∧ coord k z.2 n=0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert a s ha ih =>
    obtain ⟨N,hN⟩ := K_eventual_zero k a (h a (Finset.mem_insert_self _ _))
    obtain ⟨M,hM⟩ := ih (fun z hz => h z (Finset.mem_insert_of_mem hz))
    refine ⟨max N M,?_⟩
    intro z hz n hn
    rcases Finset.mem_insert.mp hz with rfl|hz
    · exact hN n (le_trans (le_max_left _ _) hn)
    · exact hM z hz n (le_trans (le_max_right _ _) hn)

def zeroAt (n : ℕ) : Submodule (R k) (V k) where
  carrier := {z | coord k z.1 n=0 ∧ coord k z.2 n=0}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb
    change coord k (a.1+b.1) n=0 ∧ coord k (a.2+b.2) n=0
    simp [ha.1,ha.2,hb.1,hb.2]
  smul_mem' := by
    intro r a ha
    change coord k (r*a.1) n=0 ∧ coord k (r*a.2) n=0
    simp [ha.1,ha.2]

/-- Infinitely many independent coordinate relations. No finite generating
    family can contain relations beyond a common support cutoff. -/
theorem K_not_fg : ¬ (K k).FG := by
  classical
  rintro ⟨s,hs⟩
  have hmem : ∀ z∈s,z∈K k := by
    intro z hz
    rw [← hs]
    exact Submodule.subset_span hz
  obtain ⟨N,hN⟩ := finite_uniform_zero k s hmem
  let j := 3*N
  have hj : j%3=0 := by dsimp [j]; omega
  have hspan : Submodule.span (R k) (↑s : Set (V k)) ≤ zeroAt k j := by
    apply Submodule.span_le.mpr
    intro z hz
    exact hN z hz j (by dsimp [j]; omega)
  have hbad : (delta k j,0)∈zeroAt k j := by
    apply hspan
    rw [hs]
    exact delta_first_mem k j hj
  have he : coord k (delta k j) j=0 := hbad.1
  simpa using he

/-- Scalar action is faithful: the two generators detect the scalar at each
    coordinate, since the local relation is only a line. -/
theorem faithful_action (r : R k) (h : ∀ m : M k,r • m=0) : r=0 := by
  have he1 : (r,0)∈K k := by
    apply (Submodule.Quotient.mk_eq_zero (K k)).mp
    have he : (r,0) = r • e1 k := by ext <;> simp [e1]
    change q k (r,0)=0
    rw [he,map_smul]
    exact h _
  have he2 : (0,r)∈K k := by
    apply (Submodule.Quotient.mk_eq_zero (K k)).mp
    have he : (0,r) = r • e2 k := by ext <;> simp [e2]
    change q k (0,r)=0
    rw [he,map_smul]
    exact h _
  apply R_ext k
  intro n
  have hn : n%3<3 := Nat.mod_lt n (by decide)
  have hc : n%3=0 ∨ n%3=1 ∨ n%3=2 := by omega
  rcases hc with h0|h1|h2
  · exact (he2 n).1 h0
  · exact (he1 n).2.1 h1
  · simpa using (he1 n).2.2 h2

/-- Over F₂ the underlying ring is genuinely Boolean. -/
theorem binary_idempotence (r : R (ZMod 2)) : r*r=r := by
  apply R_ext (ZMod 2)
  intro n
  rw [at_mul]
  generalize coord (ZMod 2) r n = a
  fin_cases a
  · change (0 : ZMod 2)*0=0
    simp
  · change (1 : ZMod 2)*1=1
    simp

/-- Direct mathematical negative: the projection violates the third line,
    while preserving the first two. These are boundary controls, not the
    infinite proof replaced by a finite sample. -/
example : inLine (ZMod 2) 0 1 0 := by unfold inLine; decide
example : inLine (ZMod 2) 1 0 1 := by unfold inLine; decide
example : inLine (ZMod 2) 2 1 1 := by unfold inLine; decide
example : ¬ inLine (ZMod 2) 2 1 0 := by unfold inLine; decide

end
end IMM28
