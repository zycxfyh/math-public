import DegreeRecurrence

namespace PositiveQuadratic
namespace ConstantsCandidate

universe u
variable {ι : Type u} [Fintype ι] [DecidableEq ι]

/-- A finite descending sequence driven by the same update. This isolates
the exact transient card bound; no polynomial or graph theorem is assumed. -/
def evolve (F : Finset ι → Finset ι) (A : Finset ι) : ℕ → Finset ι
  | 0 => A
  | k+1 => F (evolve F A k)

theorem evolve_step_subset {F : Finset ι → Finset ι} {A : Finset ι}
    (hF : Monotone F) (hA : F A ⊆ A) :
    ∀ k, evolve F A (k+1) ⊆ evolve F A k := by
  intro k
  induction k with
  | zero => exact hA
  | succ k ih => exact hF ih

theorem evolve_subset {F : Finset ι → Finset ι} {A : Finset ι}
    (hF : Monotone F) (hA : F A ⊆ A) {i j : ℕ} (h : i ≤ j) :
    evolve F A j ⊆ evolve F A i :=
  (antitone_nat_of_succ_le (evolve_step_subset hF hA)) h

theorem evolve_fixed_next {F : Finset ι → Finset ι} {A : Finset ι}
    {k : ℕ} (h : evolve F A (k+1) = evolve F A k) :
    evolve F A (k+2) = evolve F A (k+1) :=
  congrArg F h

theorem evolve_fixed_later {F : Finset ι → Finset ι} {A : Finset ι}
    {k : ℕ} (h : evolve F A (k+1) = evolve F A k) :
    ∀ j, k ≤ j → evolve F A (j+1) = evolve F A j := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => exact h
  | succ n hn ih => exact evolve_fixed_next ih

theorem evolve_loss {F : Finset ι → Finset ι} {A : Finset ι}
    (hF : Monotone F) (hA : F A ⊆ A) (k : ℕ)
    (h : evolve F A (k+1) ≠ evolve F A k) :
    (evolve F A (k+1)).card + (k+1) ≤ A.card := by
  induction k with
  | zero =>
    have hs := evolve_step_subset hF hA 0
    have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hs,h⟩)
    change (evolve F A 1).card < A.card at hlt
    change (evolve F A 1).card + 1 ≤ A.card
    omega
  | succ k ih =>
    have hp : evolve F A (k+1) ≠ evolve F A k :=
      fun he => h (evolve_fixed_next he)
    have hb := ih hp
    have hs := evolve_step_subset hF hA (k+1)
    have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hs,h⟩)
    omega

/-- B need not be known to be the limit, merely a common lower bound.
If it is the final set this is exactly the number of lost coordinates. -/
theorem evolve_fixed_by_loss {F : Finset ι → Finset ι} {A B : Finset ι}
    (hF : Monotone F) (hA : F A ⊆ A)
    (hB : ∀ k, B ⊆ evolve F A k) :
    evolve F A (A.card-B.card+1) = evolve F A (A.card-B.card) := by
  by_contra hn
  have h := evolve_loss hF hA (A.card-B.card) hn
  have hc := Finset.card_le_card (hB (A.card-B.card+1))
  have hc0 := Finset.card_le_card (hB 0)
  change B.card ≤ A.card at hc0
  omega

theorem evolve_fixed_later_eq {F : Finset ι → Finset ι} {A : Finset ι}
    {k : ℕ} (h : evolve F A (k+1) = evolve F A k) :
    ∀ j, k ≤ j → evolve F A j = evolve F A k := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    exact (evolve_fixed_later h n hn).trans ih

/-- Existence with the cardinal bound measured against the actual final set. -/
theorem evolve_eventually {F : Finset ι → Finset ι} {A : Finset ι}
    (hF : Monotone F) (hA : F A ⊆ A) :
    ∃ B : Finset ι, B ⊆ A ∧
      (∀ k, B ⊆ evolve F A k) ∧
      (∀ k, A.card-B.card ≤ k → evolve F A k = B) := by
  have H := evolve_fixed_by_loss (B := ∅) hF hA (fun _ => Finset.empty_subset _)
  simp only [Finset.card_empty,Nat.sub_zero] at H
  let B := evolve F A A.card
  have hB : ∀ k, B ⊆ evolve F A k := by
    intro k
    by_cases hk:k≤A.card
    · exact evolve_subset hF hA hk
    · have hs := evolve_fixed_later_eq H k (by omega)
      rw [hs] <;> exact Finset.Subset.rfl
  have H' := evolve_fixed_by_loss hF hA hB
  have hc := Finset.card_le_card (hB 0)
  have ht : A.card-B.card ≤ A.card := Nat.sub_le _ _
  have he := evolve_fixed_later_eq H' A.card ht
  refine ⟨B,hB 0,hB,?_⟩
  intro k hk
  exact (evolve_fixed_later_eq H' k hk).trans he.symm

/-- Optional constant term, linear terms, ordered quadratic terms.
There is intentionally no nonempty hypothesis. -/
structure RawSupport where
  C : Finset ι
  L : ι → Finset ι
  Q : ι → Finset (ι × ι)

namespace RawSupport
variable (R : RawSupport (ι := ι))

def nextLive (S : Finset ι) : Finset ι :=
  Finset.univ.filter fun i =>
    i ∈ R.C ∨ (∃ j ∈ R.L i, j ∈ S) ∨
      (∃ p ∈ R.Q i, p.1 ∈ S ∧ p.2 ∈ S)

def nextActive (S D : Finset ι) : Finset ι :=
  Finset.univ.filter fun i =>
    (∃ j ∈ R.L i, j ∈ S ∧ j ∈ D) ∨
      (∃ p ∈ R.Q i, p.1 ∈ S ∧ p.2 ∈ S ∧ (p.1 ∈ D ∨ p.2 ∈ D))

theorem nextLive_mono : Monotone R.nextLive := by
  intro S T h i hi
  simp only [nextLive,Finset.mem_filter,Finset.mem_univ,true_and] at hi ⊢
  rcases hi with hi|⟨j,hj,hs⟩|⟨p,hp,h1,h2⟩
  · exact Or.inl hi
  · exact Or.inr (Or.inl ⟨j,hj,h hs⟩)
  · exact Or.inr (Or.inr ⟨p,hp,h h1,h h2⟩)

theorem nextActive_mono {S T D E : Finset ι}
    (h : S ⊆ T) (h' : D ⊆ E) :
    R.nextActive S D ⊆ R.nextActive T E := by
  intro i hi
  simp only [nextActive,Finset.mem_filter,Finset.mem_univ,true_and] at hi ⊢
  rcases hi with ⟨j,hj,hs,hd⟩|⟨p,hp,h1,h2,hd⟩
  · exact Or.inl ⟨j,hj,h hs,h' hd⟩
  · exact Or.inr ⟨p,hp,h h1,h h2,hd.imp (fun hx => h' hx) (fun hx => h' hx)⟩

theorem active_sub_live (S D : Finset ι) : R.nextActive S D ⊆ R.nextLive S := by
  intro i hi
  simp only [nextActive,Finset.mem_filter,Finset.mem_univ,true_and] at hi
  simp only [nextLive,Finset.mem_filter,Finset.mem_univ,true_and]
  rcases hi with ⟨j,hj,hs,_⟩|⟨p,hp,h1,h2,_⟩
  · exact Or.inr (Or.inl ⟨j,hj,hs⟩)
  · exact Or.inr (Or.inr ⟨p,hp,h1,h2⟩)

def live (k : ℕ) : Finset ι := evolve R.nextLive Finset.univ k

def active : ℕ → Finset ι
  | 0 => Finset.univ
  | k+1 => R.nextActive (R.live k) (active k)

theorem live_desc (k : ℕ) : R.live (k+1) ⊆ R.live k :=
  evolve_step_subset R.nextLive_mono (Finset.subset_univ _) k

theorem active_desc (k : ℕ) : R.active (k+1) ⊆ R.active k := by
  induction k with
  | zero => exact Finset.subset_univ _
  | succ k ih => exact R.nextActive_mono (R.live_desc k) ih

theorem active_live (k : ℕ) : R.active k ⊆ R.live k := by
  cases k with
  | zero => exact Finset.Subset.rfl
  | succ k => exact R.active_sub_live _ _

/-- Once nonzero support stabilizes, the positive-degree update becomes
a fixed monotone map on the surviving coordinates. -/
theorem active_from_stable (t : ℕ) (h : ∀ k, t ≤ k → R.live k = R.live t) :
    ∀ k, R.active (t+k) = evolve (R.nextActive (R.live t)) (R.active t) k := by
  intro k
  induction k with
  | zero => simp [evolve]
  | succ k ih =>
    rw [Nat.add_succ,active,h (t+k) (Nat.le_add_right t k),ih,evolve]


/-- Two-stage descent: the final active cardinal, not twice the number
of coordinates, controls the maximum transient. -/
theorem joint_stabilization :
    ∃ (S D : Finset ι) (T : ℕ), D ⊆ S ∧
      T ≤ Fintype.card ι-D.card ∧
      (∀ k, T ≤ k → R.live k = S ∧ R.active k = D) := by
  obtain ⟨S,_,_,hS⟩ := evolve_eventually R.nextLive_mono
    (A := Finset.univ) (Finset.subset_univ _)
  let t := (Finset.univ : Finset ι).card-S.card
  have hstable : ∀ k, t≤k → R.live k = R.live t := by
    intro k hk
    exact (hS k hk).trans (hS t (le_refl _)).symm
  have hSt : R.live t=S := hS t (le_refl _)
  have hA : R.nextActive (R.live t) (R.active t) ⊆ R.active t :=
    R.active_desc t
  obtain ⟨D,hD,_,hDstable⟩ := evolve_eventually
    (F := R.nextActive (R.live t))
    (fun _ _ h => R.nextActive_mono (fun _ h' => h') h) hA
  let T := t+(R.active t).card-D.card
  have hDS : D ⊆ S := by
    rw [← hSt]
    exact hD.trans (R.active_live t)
  have hActCard : (R.active t).card ≤ S.card :=
    Finset.card_le_card (hSt ▸ R.active_live t)
  have hDCard := Finset.card_le_card hD
  have hSCard : S.card ≤ (Finset.univ : Finset ι).card :=
    Finset.card_le_card (Finset.subset_univ _)
  have hT : T ≤ Fintype.card ι-D.card := by
    change t+(R.active t).card-D.card ≤ Fintype.card ι-D.card
    have ht : t=(Finset.univ : Finset ι).card-S.card := rfl
    rw [← Finset.card_univ]
    omega
  refine ⟨S,D,T,hDS,hT,?_⟩
  intro k hk
  have htk:t≤k := by dsimp [T] at hk; omega
  have hdiff:(R.active t).card-D.card≤k-t := by dsimp [T] at hk; omega
  constructor
  · exact hS k htk
  · have H := R.active_from_stable t hstable (k-t)
    rw [show t+(k-t)=k by omega] at H
    exact H.trans (hDstable _ hdiff)


end RawSupport
end ConstantsCandidate
end PositiveQuadratic

#print axioms PositiveQuadratic.ConstantsCandidate.RawSupport.joint_stabilization
