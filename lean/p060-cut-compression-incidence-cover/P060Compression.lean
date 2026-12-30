-- Candidate qualification input: candidate. Reachability is by the actual union/intersection moves.
import P060CoverBudget
import Mathlib.Tactic.Ring
open scoped BigOperators
open Finset
namespace P060
variable {I W : Type*} [DecidableEq I] [DecidableEq W]

def col (S : Finset I) (N : I → Finset W) (w : W) : ℕ :=
  ∑ i ∈ S, if w ∈ N i then 1 else 0

def pot (S : Finset I) (N : I → Finset W) : ℕ :=
  ∑ i ∈ S, (N i).card ^ 2

def move (N : I → Finset W) (u v : I) : I → Finset W :=
  fun i => if i = u then N u ∪ N v else
    if i = v then N u ∩ N v else N i

lemma sum_pair {S : Finset I} {u v : I} (hu : u ∈ S) (hv : v ∈ S)
    (hne : u ≠ v) (f : I → ℕ) :
    (∑ i ∈ S, f i) = f u + f v + ∑ i ∈ (S.erase u).erase v, f i := by
  have hv' : v ∈ S.erase u := mem_erase.mpr ⟨hne.symm,hv⟩
  have hh : insert u (insert v ((S.erase u).erase v)) = S := by
    rw [insert_erase hv',insert_erase hu]
  conv_lhs => rw [← hh]
  rw [sum_insert (by simp [hne]), sum_insert (notMem_erase _ _), add_assoc]

lemma move_sum {S : Finset I} {u v : I} (hu : u ∈ S) (hv : v ∈ S)
    (hne : u ≠ v) (N : I → Finset W) (g : Finset W → ℕ) :
    (∑ i ∈ S, g (move N u v i)) =
      g (N u ∪ N v) + g (N u ∩ N v) +
        ∑ i ∈ (S.erase u).erase v, g (N i) := by
  rw [sum_pair hu hv hne]
  simp only [move, if_pos rfl, if_neg hne.symm]
  congr 1
  apply sum_congr rfl
  intro i hi
  have hi' := mem_erase.mp hi
  have hnu := (mem_erase.mp hi'.2).1
  simp [hnu,hi'.1]

lemma move_mass {S : Finset I} {u v : I} (hu : u ∈ S) (hv : v ∈ S)
    (hne : u ≠ v) (N : I → Finset W) :
    mass S (move N u v) = mass S N := by
  unfold mass
  rw [move_sum hu hv hne, sum_pair hu hv hne]
  rw [Finset.card_union_add_card_inter]

lemma move_col {S : Finset I} {u v : I} (hu : u ∈ S) (hv : v ∈ S)
    (hne : u ≠ v) (N : I → Finset W) (w : W) :
    col S (move N u v) w = col S N w := by
  unfold col
  rw [move_sum hu hv hne N (fun T => if w ∈ T then 1 else 0), sum_pair hu hv hne]
  by_cases h1 : w ∈ N u <;> by_cases h2 : w ∈ N v <;>
    simp [h1,h2]

lemma move_cap {S : Finset I} {u v : I} {a : ℕ} (N : I → Finset W)
    (hcap : ∀ i ∈ S, (N i).card ≤ a)
    (hu : (N u).card ≤ a/2) (hv : (N v).card ≤ a/2) :
    ∀ i ∈ S, (move N u v i).card ≤ a := by
  intro i hi
  by_cases hiu : i = u
  · subst i
    simp [move]
    have h := card_union_le (N u) (N v)
    omega
  by_cases hiv : i = v
  · subst i
    simp only [move,if_neg hiu,if_pos rfl]
    exact (card_le_card inter_subset_right).trans (by omega)
  · simpa [move,hiu,hiv] using hcap i hi

lemma square_gain (A B : Finset W) (h1 : ¬ A ⊆ B) (h2 : ¬ B ⊆ A) :
    A.card^2+B.card^2 < (A∪B).card^2+(A∩B).card^2 := by
  let z := (A∩B).card
  have hA : z < A.card := by
    apply lt_of_not_ge
    intro h
    have he : A∩B = A := eq_of_subset_of_card_le inter_subset_left h
    exact h1 (he ▸ inter_subset_right)
  have hB : z < B.card := by
    apply lt_of_not_ge
    intro h
    have he : A∩B = B := eq_of_subset_of_card_le inter_subset_right h
    exact h2 (he ▸ inter_subset_left)
  let x := A.card-z
  let y := B.card-z
  have hx : 0 < x := by dsimp [x]; omega
  have hy : 0 < y := by dsimp [y]; omega
  have eA : A.card = x+z := by dsimp [x]; omega
  have eB : B.card = y+z := by dsimp [y]; omega
  have eU : (A∪B).card = x+y+z := by
    have h := card_union_add_card_inter A B
    change (A∪B).card + z = A.card+B.card at h
    omega
  change A.card^2+B.card^2 < (A∪B).card^2+z^2
  rw [eA,eB,eU]
  have h : (x+z)^2+(y+z)^2+2*x*y=(x+y+z)^2+z^2 := by ring
  have hp : 0 < 2*x*y := Nat.mul_pos (Nat.mul_pos (by decide) hx) hy
  omega

lemma move_gain {S : Finset I} {u v : I} (hu : u ∈ S) (hv : v ∈ S)
    (hne : u ≠ v) (N : I → Finset W) (h1 : ¬ N u ⊆ N v)
    (h2 : ¬ N v ⊆ N u) :
    pot S N < pot S (move N u v) := by
  unfold pot
  rw [move_sum hu hv hne N (fun T => T.card^2), sum_pair hu hv hne]
  exact Nat.add_lt_add_right (square_gain (N u) (N v) h1 h2) _

inductive Reach (S : Finset I) (a : ℕ) (N : I → Finset W) :
    (I → Finset W) → Prop
  | refl : Reach S a N N
  | step {M : I → Finset W} (prev : Reach S a N M) {u v : I}
      (hu : u ∈ S) (hv : v ∈ S) (hne : u ≠ v)
      (du : (M u).card ≤ a/2) (dv : (M v).card ≤ a/2)
      (h1 : ¬ M u ⊆ M v) (h2 : ¬ M v ⊆ M u) :
      Reach S a N (move M u v)

theorem reach_invariants {S : Finset I} {a : ℕ} {N M : I → Finset W}
    (hcap : ∀ i ∈ S, (N i).card ≤ a) (h : Reach S a N M) :
    (∀ i ∈ S,(M i).card ≤ a) ∧ mass S M = mass S N ∧
      (∀ w,col S M w = col S N w) := by
  induction h with
  | refl => exact ⟨hcap,rfl,fun _ => rfl⟩
  | step prev hu hv hne du dv h1 h2 ih =>
    rcases ih with ⟨hc,hm,hw⟩
    exact ⟨move_cap _ hc du dv,(move_mass hu hv hne _).trans hm,
      fun w => (move_col hu hv hne _ w).trans (hw w)⟩

lemma pot_bounded {S : Finset I} {a : ℕ} (N : I → Finset W)
    (hc : ∀ i ∈ S,(N i).card ≤ a) :
    pot S N ≤ S.card*a^2 := by
  unfold pot
  calc
    (∑ i ∈ S,(N i).card^2) ≤ ∑ i ∈ S,a^2 := by
      apply sum_le_sum
      intro i hi
      exact Nat.pow_le_pow_left (hc i hi) _
    _ = S.card*a^2 := by simp

/-- A finite sequence of the original legal moves reaches a low chain.
    No appeal to a linear-forest recoloring result is hidden here. -/
theorem reach_terminal (S : Finset I) (N : I → Finset W) (a : ℕ)
    (hcap : ∀ i ∈ S,(N i).card ≤ a) :
    ∃ M, Reach S a N M ∧ LowChain S M (a/2+1) := by
  classical
  let U := (range (S.card*a^2+1)).filter
    (fun d => ∃ M, Reach S a N M ∧ pot S M = d)
  have hU : U.Nonempty := by
    refine ⟨pot S N,mem_filter.mpr ⟨mem_range.mpr ?_,N,Reach.refl,rfl⟩⟩
    have := pot_bounded N hcap
    omega
  obtain ⟨d,hd,hmax⟩ := Finset.exists_max_image U (fun n => n) hU
  rcases (mem_filter.mp hd).2 with ⟨M,hM,eqd⟩
  refine ⟨M,hM,?_⟩
  intro u hu v hv du dv
  by_cases h1 : M u ⊆ M v
  · exact Or.inl h1
  by_cases h2 : M v ⊆ M u
  · exact Or.inr h2
  exfalso
  have hne : u ≠ v := by intro h; subst v; exact h1 (fun _ h => h)
  have hnext : Reach S a N (move M u v) :=
    Reach.step hM hu hv hne (by omega) (by omega) h1 h2
  have hc := (reach_invariants hcap hnext).1
  have hp := pot_bounded (move M u v) hc
  have hin : pot S (move M u v) ∈ U :=
    mem_filter.mpr ⟨mem_range.mpr (by omega),move M u v,hnext,rfl⟩
  have hmax' := hmax _ hin
  have hgt := move_gain hu hv hne M h1 h2
  omega

theorem compressed_cover (S : Finset I) (N : I → Finset W) (a : ℕ)
    (hcap : ∀ i ∈ S,(N i).card ≤ a) :
    ∃ M, Reach S a N M ∧
      (∀ i ∈ S,(M i).card ≤ a) ∧ mass S M = mass S N ∧
      (∀ w,col S M w = col S N w) ∧
      ∃ L R, Covers S M L R ∧ budget (a/2+1) (L.card+R.card) ≤ mass S N := by
  obtain ⟨M,hM,hchain⟩ := reach_terminal S N a hcap
  obtain ⟨hc,hm,hw⟩ := reach_invariants hcap hM
  obtain ⟨L,R,hcover,hbound⟩ := terminal_cover S M (by omega) hchain
  exact ⟨M,hM,hc,hm,hw,L,R,hcover,by rw [hm] at hbound; exact hbound⟩

end P060

