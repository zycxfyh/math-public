/- UNCOMPILED. Möbius existence/uniqueness for the existing reference
   FiniteBoundedPoset interface using a finite rank. This proof does not rely
   on the previous height<=3-specific canonicalMu. At height 4 only five
   recurrences are required; no materialization of the large plane occurs. -/
import Height4PlaneSupportsDraft
set_option autoImplicit false

namespace NCIHeight4.Mobius
open NCIHeight3.Poset
open NCIHeight4
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
variable {α : Type} [DecidableEq α]

def iterate (P : FiniteBoundedPoset α) : Nat → α → Int
  | 0 => fun _ => 0
  | n+1 => fun x => if x=P.top then 1 else
    -((P.elems.filter (aboveB P x)).map (iterate P n)).sum

/-- Exact finite recurrence stabilizes once all strict upper neighbours have
    already stabilized; the rank is merely a well-founded measure. -/
theorem iterate_stable (P : FiniteBoundedPoset α) (rank : α → Nat)
    (drop : ∀ x y, aboveB P x y = true → rank y < rank x) :
    ∀ n x, rank x < n → iterate P n x = iterate P (n+1) x := by
  intro n
  induction n with
  | zero => intro x h; omega
  | succ n ih =>
    intro x hx
    by_cases ht : x=P.top
    · simp [iterate,ht]
    · change (if x=P.top then 1 else
        -((P.elems.filter (aboveB P x)).map (iterate P n)).sum) =
        (if x=P.top then 1 else
        -((P.elems.filter (aboveB P x)).map (iterate P (n+1))).sum)
      rw [if_neg ht,if_neg ht]
      congr 2
      apply List.map_congr_left
      intro y hy
      have hlt := drop x y (List.mem_filter.mp hy).2
      exact ih y (by omega)

theorem exists_rank_mobius (P : FiniteBoundedPoset α) (rank : α → Nat) (H : Nat)
    (bounded : ∀ x, rank x ≤ H)
    (drop : ∀ x y, aboveB P x y = true → rank y < rank x) :
    ∃ mu : α → Int, Mobius P mu := by
  refine ⟨iterate P (H+1), ?_, ?_⟩
  · simp [iterate]
  · intro x hx
    have he := iterate_stable P rank drop (H+1) x (by have := bounded x; omega)
    -- One unfold at the upper iteration gives the same whole finite sum.
    change iterate P (H+1) x =
      -((P.elems.filter (aboveB P x)).map (iterate P (H+1))).sum
    conv_lhs => rw [he]
    change (if x=P.top then 1 else
        -((P.elems.filter (aboveB P x)).map (iterate P (H+1))).sum) = _
    rw [if_neg hx]

theorem arbitrary_mu_eq_iterate (P : FiniteBoundedPoset α) (rank : α → Nat)
    (drop : ∀ x y, aboveB P x y = true → rank y < rank x)
    (mu : α → Int) (hmu : Mobius P mu) :
    ∀ n x, rank x < n → mu x = iterate P n x := by
  intro n
  induction n with
  | zero => intro x h; omega
  | succ n ih =>
    intro x hx
    by_cases ht : x=P.top
    · subst x
      rw [hmu.1]
      simp [iterate]
    · rw [hmu.2 x ht]
      change -((P.elems.filter (aboveB P x)).map mu).sum =
        (if x=P.top then 1 else
          -((P.elems.filter (aboveB P x)).map (iterate P n)).sum)
      rw [if_neg ht]
      congr 2
      apply List.map_congr_left
      intro y hy
      have hlt := drop x y (List.mem_filter.mp hy).2
      exact ih y (by omega)

theorem unique_rank_mobius (P : FiniteBoundedPoset α) (rank : α → Nat) (H : Nat)
    (bounded : ∀ x, rank x ≤ H)
    (drop : ∀ x y, aboveB P x y = true → rank y < rank x)
    (mu nu : α → Int) (hm : Mobius P mu) (hn : Mobius P nu) :
    mu=nu := by
  funext x
  have h : rank x < H+1 := by have := bounded x; omega
  exact (arbitrary_mu_eq_iterate P rank drop mu hm (H+1) x h).trans
    (arbitrary_mu_eq_iterate P rank drop nu hn (H+1) x h).symm

/-- Translate the reference List-based recurrence into native finite sums
    once, under the already-required nodup enumeration. -/
theorem list_sum_finset (xs : List α) (h : xs.Nodup) (f : α → Int) :
    (xs.map f).sum = ∑ x ∈ xs.toFinset, f x := by
  classical
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hn := List.nodup_cons.mp h
    rw [List.map_cons,List.sum_cons,List.toFinset_cons,
      Finset.sum_insert (by simpa using hn.1),ih hn.2]

variable {X L : Type} [Fintype X] [DecidableEq X] (G : PlaneSupports X L)

def P : FiniteBoundedPoset (Closed G) := reflectOrder (supportsOrder G)

theorem drop_level (x y : Closed G) (h : aboveB (P G) x y = true) :
    level G y < level G x := by
  have hlt := (aboveBIff (P G) x y).mp h
  exact strict_level G x y ((reflectedLe (supportsOrder G) x y).mp hlt.1) hlt.2

theorem mobius_exists_unique :
    ∃ mu : Closed G → Int, Mobius (P G) mu ∧
      ∀ nu : Closed G → Int, Mobius (P G) nu → mu=nu := by
  classical
  obtain ⟨mu,hm⟩ := exists_rank_mobius (P G) (level G) 4 (level_le_four G) (drop_level G)
  exact ⟨mu,hm,fun nu hn =>
    unique_rank_mobius (P G) (level G) 4 (level_le_four G) (drop_level G) mu nu hm hn⟩

def upper (S : Closed G) : Finset (Closed G) :=
  Finset.univ.filter (fun T : Closed G => T.val ⊂ S.val)

theorem upper_membership (S T : Closed G) :
    T ∈ upper G S ↔ aboveB (P G) S T = true := by
  classical
  simp only [upper,Finset.mem_filter,Finset.mem_univ,true_and]
  rw [aboveBIff,Lt]
  unfold P
  rw [reflectedLe]
  change T.val ⊂ S.val ↔ T.val ⊆ S.val ∧ S ≠ T
  rw [Finset.ssubset_iff_subset_ne]
  constructor
  · rintro ⟨h,hn⟩
    exact ⟨h,fun he => hn (congrArg Subtype.val he.symm)⟩
  · rintro ⟨h,hn⟩
    exact ⟨h,fun he => hn (Subtype.ext he.symm)⟩

theorem actual_upper_sum (S : Closed G) (mu : Closed G → Int) :
    (((P G).elems.filter (aboveB (P G) S)).map mu).sum =
      ∑ T ∈ upper G S, mu T := by
  classical
  rw [list_sum_finset _ ((P G).nodup.filter _) mu]
  congr 1
  ext T
  simp only [List.mem_toFinset,List.mem_filter,upper_membership]
  constructor
  · exact And.right
  · intro h
    exact ⟨(P G).complete T,h⟩

theorem recurrence_upper (mu : Closed G → Int) (hm : Mobius (P G) mu)
    (S : Closed G) (h : S ≠ (P G).top) : mu S = -∑ T ∈ upper G S, mu T := by
  rw [hm.2 S h,actual_upper_sum]

end
end NCIHeight4.Mobius
