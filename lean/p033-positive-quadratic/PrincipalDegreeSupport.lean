import GraphCriterion

namespace PositiveQuadratic
universe u
variable {ι : Type u} [Fintype ι] [DecidableEq ι]

namespace Support
variable (S : Support (ι := ι))

/-- Degree of a polarized principal multiplication, with the original
input of degree 1 fixed in the right slot. Both ordered quadratic
inputs occur, since the multiplication is symmetric. -/
def principalStep (d : ι → ℕ) (i : ι) : ℕ :=
  max ((S.L i).sup d)
    ((S.Q i).sup (fun p => 1 + max (d p.1) (d p.2)))

def principalDegrees : ℕ → ι → ℕ
  | 0 => fun _ => 1
  | k+1 => S.principalStep (principalDegrees k)

theorem principalLinear_le (d : ι → ℕ) {i j : ι}
    (h : j ∈ S.L i) : d j ≤ S.principalStep d i :=
  (Finset.le_sup h).trans (le_max_left _ _)

theorem principalQuadratic_le (d : ι → ℕ) {i : ι} {p : ι × ι}
    (h : p ∈ S.Q i) :
    1 + max (d p.1) (d p.2) ≤ S.principalStep d i :=
  (Finset.le_sup (f := fun x : ι × ι => 1 + max (d x.1) (d x.2)) h).trans
    (le_max_right _ _)

theorem principalStep_mono : Monotone S.principalStep := by
  intro d e h i
  unfold principalStep
  apply max_le_max
  · exact Finset.sup_le (fun j hj => (h j).trans (Finset.le_sup hj))
  · apply Finset.sup_le
    intro p hp
    exact (Nat.add_le_add_left (max_le_max (h p.1) (h p.2)) 1).trans (Finset.le_sup (f := fun q : ι × ι => 1 + max (e q.1) (e q.2)) hp)

theorem principalDegrees_mono : Monotone S.principalDegrees := by
  apply monotone_nat_of_le_succ
  intro k
  induction k with
  | zero =>
    intro i
    rcases S.nonempty i with ⟨j,hj⟩|⟨p,hp⟩
    · exact S.principalLinear_le (fun _ => 1) hj
    · exact (by decide : 1 ≤ 1 + max 1 1).trans
        (S.principalQuadratic_le (fun _ => 1) hp)
  | succ k ih => exact S.principalStep_mono ih

theorem principalDegrees_pos (k : ℕ) (i : ι) :
    1 ≤ S.principalDegrees k i :=
  S.principalDegrees_mono (Nat.zero_le k) i

theorem principalDegrees_le_succ (k : ℕ) (i : ι) :
    S.principalDegrees k i ≤ k+1 := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    rw [principalDegrees,principalStep]
    apply max_le
    · exact Finset.sup_le (fun j _ => (ih j).trans (by omega))
    · apply Finset.sup_le
      intro p hp
      have h := max_le (ih p.1) (ih p.2)
      omega

/-- Any plenary feasible degree weights also bound the polarized
principal recurrence, as each weight is at least 1. -/
theorem principalDegrees_le_feasible (w : ι → ℕ) (hw : S.feasible w) :
    ∀ k i, S.principalDegrees k i ≤ w i := by
  intro k
  induction k with
  | zero => exact hw.1
  | succ k ih =>
    intro i
    rw [principalDegrees,principalStep]
    apply max_le
    · apply Finset.sup_le
      intro j hj
      exact (ih j).trans (hw.2.1 i j hj)
    · apply Finset.sup_le
      intro p hp
      have hl := ih p.1
      have hr := ih p.2
      have hsum := hw.2.2 i p hp
      have hposl := hw.1 p.1
      have hposr := hw.1 p.2
      omega

/-- Bounded positive monotone degree sequences yield maxima. The
linear edges weakly decrease and both quadratic edges strictly
decrease. Exponentiating these maxima gives actual plenary weights. -/
theorem feasible_of_principal_bounded (M : ℕ)
    (hM : ∀ k i, S.principalDegrees k i ≤ M) :
    ∃ w : ι → ℕ, S.feasible w ∧ ∀ i, w i ≤ 2^(M-1) := by
  let p (i : ι) : ℕ := sSup (Set.range (fun k => S.principalDegrees k i))
  have hb (i : ι) : BddAbove (Set.range (fun k => S.principalDegrees k i)) :=
    ⟨M,by rintro _ ⟨k,rfl⟩; exact hM k i⟩
  have hpmax (k : ℕ) (i : ι) : S.principalDegrees k i ≤ p i :=
    le_csSup (hb i) ⟨k,rfl⟩
  have hpatt (i : ι) : ∃ k, S.principalDegrees k i = p i :=
    Nat.sSup_mem (Set.range_nonempty _) (hb i)
  have hpos (i : ι) : 1 ≤ p i := hpmax 0 i
  have hpM (i : ι) : p i ≤ M := by
    obtain ⟨k,hk⟩ := hpatt i
    rw [← hk]
    exact hM k i
  have hL (i j : ι) (hj : j ∈ S.L i) : p j ≤ p i := by
    obtain ⟨k,hk⟩ := hpatt j
    rw [← hk]
    exact (S.principalLinear_le (S.principalDegrees k) hj).trans (hpmax (k+1) i)
  have hQ (i : ι) (q : ι × ι) (hq : q ∈ S.Q i) :
      1 + max (p q.1) (p q.2) ≤ p i := by
    obtain ⟨a,ha⟩ := hpatt q.1
    obtain ⟨b,hb⟩ := hpatt q.2
    have h1 : p q.1 ≤ S.principalDegrees (max a b) q.1 :=
      ha ▸ S.principalDegrees_mono (le_max_left a b) q.1
    have h2 : p q.2 ≤ S.principalDegrees (max a b) q.2 :=
      hb ▸ S.principalDegrees_mono (le_max_right a b) q.2
    exact (Nat.add_le_add_left (max_le_max h1 h2) 1).trans
      ((S.principalQuadratic_le (S.principalDegrees (max a b)) hq).trans
        (hpmax (max a b+1) i))
  let w (i : ι) := 2^(p i-1)
  refine ⟨w,⟨fun _ => Nat.one_le_pow _ _ (by decide),?_,?_⟩,?_⟩
  · intro i j hj
    exact Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_right (hL i j hj) 1)
  · intro i q hq
    have hh := hQ i q hq
    have ht := hpos q.1
    have hu := hpos q.2
    have hi := hpos i
    let a := max (p q.1-1) (p q.2-1)
    have ha : a+1 ≤ p i-1 := by dsimp [a]; omega
    change 2^(p q.1-1)+2^(p q.2-1) ≤ 2^(p i-1)
    calc
      _ ≤ 2^a+2^a := add_le_add
        (Nat.pow_le_pow_right (by decide) (le_max_left _ _))
        (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
      _ = 2^(a+1) := by rw [pow_succ]; omega
      _ ≤ _ := Nat.pow_le_pow_right (by decide) ha
  · intro i
    exact Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_right (hpM i) 1)

theorem principal_bounded_iff_noQuadraticCycle :
    (∃ M,∀ k i, S.principalDegrees k i ≤ M) ↔ S.noQuadraticCycle := by
  constructor
  · rintro ⟨M,hM⟩
    obtain ⟨w,hw,_⟩ := S.feasible_of_principal_bounded M hM
    exact S.noQuadraticCycle_of_feasible hw
  · intro h
    obtain ⟨w,hw⟩ := S.feasible_of_noQuadraticCycle h
    classical
    exact ⟨Finset.univ.sup w,fun k i =>
      (S.principalDegrees_le_feasible w hw k i).trans
        (Finset.le_sup (Finset.mem_univ i))⟩

theorem plenary_degrees_rank_bound (M : ℕ)
    (hM : ∀ k i, S.principalDegrees k i ≤ M) :
    ∀ k i, S.degrees k i ≤ 2^(min (Fintype.card ι-1) (M-1)) := by
  obtain ⟨w,hw,hwB⟩ := S.feasible_of_principal_bounded M hM
  have hB : ∀ k i,S.degrees k i ≤ 2^(M-1) := fun k i =>
    (S.degrees_le_feasible w hw k i).trans (hwB i)
  have hd := S.bounded_degree_sharp_upper ⟨2^(M-1),hB⟩
  intro k i
  by_cases h : Fintype.card ι-1 ≤ M-1
  · rw [min_eq_left h]; exact hd k i
  · rw [min_eq_right (by omega)]; exact hB k i

#print axioms principal_bounded_iff_noQuadraticCycle
#print axioms plenary_degrees_rank_bound
end Support
end PositiveQuadratic
