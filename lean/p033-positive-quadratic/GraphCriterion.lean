import SharpFamily
namespace PositiveQuadratic
open Relation
universe u
variable {ι : Type u} [Fintype ι] [DecidableEq ι]
namespace Support
variable (S : Support (ι := ι))

/-- Directed edge from an output coordinate to an input on which it depends. -/
def depends (i j : ι) : Prop :=
  j ∈ S.L i ∨ ∃ p ∈ S.Q i, j = p.1 ∨ j = p.2

/-- A quadratic input edge is internal to an SCC precisely when its input
    can reach the output. The forbidden cycles predicate rules these out. -/
def noQuadraticCycle : Prop :=
  ∀ i p, p ∈ S.Q i →
    ¬ ReflTransGen S.depends p.1 i ∧ ¬ ReflTransGen S.depends p.2 i

theorem feasible_monotone_path {w : ι → ℕ} (hw : S.feasible w) {i j : ι}
    (h : ReflTransGen S.depends i j) : w j ≤ w i := by
  induction h with
  | refl => exact le_rfl
  | tail hpre hedge ih =>
    apply le_trans ?_ ih
    rcases hedge with hL|⟨p,hp,rfl|rfl⟩
    · exact hw.2.1 _ _ hL
    · have := hw.2.2 _ _ hp
      omega
    · have := hw.2.2 _ _ hp
      omega

theorem noQuadraticCycle_of_feasible {w : ι → ℕ} (hw : S.feasible w) :
    S.noQuadraticCycle := by
  intro i p hp
  constructor <;> intro h
  · have hpath := S.feasible_monotone_path hw h
    have hsum := hw.2.2 i p hp
    have hpos := hw.1 p.2
    omega
  · have hpath := S.feasible_monotone_path hw h
    have hsum := hw.2.2 i p hp
    have hpos := hw.1 p.1
    omega

noncomputable def reachable (i : ι) : Finset ι := by
  classical exact Finset.univ.filter (fun j => ReflTransGen S.depends i j)

theorem mem_reachable {i j : ι} : j ∈ S.reachable i ↔ ReflTransGen S.depends i j := by
  classical
  simp [reachable]

theorem reachable_nonempty (i : ι) : (S.reachable i).Nonempty :=
  ⟨i,S.mem_reachable.mpr ReflTransGen.refl⟩

theorem reachable_subset_of_edge {i j : ι} (h : S.depends i j) :
    S.reachable j ⊆ S.reachable i := by
  intro x hx
  exact S.mem_reachable.mpr ((ReflTransGen.single h).trans (S.mem_reachable.mp hx))

theorem reachable_card_strict_of_oneway {i j : ι} (h : S.depends i j)
    (hback : ¬ ReflTransGen S.depends j i) :
    (S.reachable j).card < (S.reachable i).card := by
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨S.reachable_subset_of_edge h,?_⟩
  intro he
  have hi : i ∈ S.reachable i := S.mem_reachable.mpr ReflTransGen.refl
  rw [← he] at hi
  exact hback (S.mem_reachable.mp hi)

theorem feasible_of_noQuadraticCycle (h : S.noQuadraticCycle) :
    ∃ w : ι → ℕ, S.feasible w := by
  let a (i : ι) : ℕ := (S.reachable i).card
  let w (i : ι) : ℕ := 2 ^ a i
  refine ⟨w,⟨fun _ => Nat.one_le_pow _ _ (by decide),?_,?_⟩⟩
  · intro i j hj
    exact Nat.pow_le_pow_right (by decide)
      (Finset.card_le_card (S.reachable_subset_of_edge (Or.inl hj)))
  · intro i p hp
    have h1 := S.reachable_card_strict_of_oneway
      (Or.inr ⟨p,hp,Or.inl rfl⟩) (h i p hp).1
    have h2 := S.reachable_card_strict_of_oneway
      (Or.inr ⟨p,hp,Or.inr rfl⟩) (h i p hp).2
    let b := max (a p.1) (a p.2)
    have hb : b+1 ≤ a i := Nat.succ_le_of_lt (max_lt h1 h2)
    change 2 ^ a p.1 + 2 ^ a p.2 ≤ 2 ^ a i
    calc
      _ ≤ 2 ^ b + 2 ^ b :=
        add_le_add (Nat.pow_le_pow_right (by decide) (le_max_left _ _))
          (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
      _ = 2 ^ (b+1) := by rw [pow_succ]; omega
      _ ≤ _ := Nat.pow_le_pow_right (by decide) hb

theorem bounded_iff_noQuadraticCycle :
    (∃ B : ℕ, ∀ k i, S.degrees k i ≤ B) ↔ S.noQuadraticCycle := by
  rw [S.bounded_iff_feasible]
  exact ⟨fun ⟨w,hw⟩ => S.noQuadraticCycle_of_feasible hw, S.feasible_of_noQuadraticCycle⟩

end Support
namespace System
variable (F : System (ι := ι) ℚ≥0)
theorem rational_bounded_iff_noQuadraticCycle :
    (∃ B : ℕ, ∀ k i, (F.rational.coordinates k i).totalDegree ≤ B) ↔
      F.S.noQuadraticCycle := by
  simp only [F.rational_degree]
  exact F.S.bounded_iff_noQuadraticCycle
end System
#print axioms Support.bounded_iff_noQuadraticCycle
#print axioms System.rational_bounded_iff_noQuadraticCycle
end PositiveQuadratic

