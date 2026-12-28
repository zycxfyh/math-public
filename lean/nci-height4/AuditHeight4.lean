import Height4SharpDraft
set_option autoImplicit false
open scoped BigOperators
open NCIHeight3.Poset NCIHeight4
open NCIHeight4.Mobius (P upper recurrence_upper)
open NCIHeight4.Block
open NCIHeight4.Family (point nonempty_ne_top)
noncomputable section
namespace NCIHeight4.Audit

-- Independent import of the actual final statement, and material dependencies.
#check NCIHeight4.Sharp.height_four_counterexample
#check NCIHeight4.Counting.actual_marking_exists
#check NCIHeight4.no_five_strict_edges
#check NCIHeight4.four_strict_edges
#check NCIHeight4.Family.no_family_expression
#check NCIHeight4.Block.actual_admissibility
#print axioms NCIHeight4.Sharp.height_four_counterexample
#print axioms NCIHeight4.Counting.actual_marking_exists
#print axioms NCIHeight4.Counting.fewer_candidates_than_scale
#print axioms NCIHeight4.Counting.first_moment
#print axioms NCIHeight4.Counting.second_moment
#print axioms NCIHeight4.Counting.many_short_lines_fixed
#print axioms NCIHeight4.Counting.finite_first_moment_finset
#print axioms NCIHeight4.Affine.fixedPrime
#print axioms NCIHeight4.no_five_strict_edges
#print axioms NCIHeight4.four_strict_edges
#print axioms NCIHeight4.Mobius.mobius_exists_unique
#print axioms NCIHeight4.Block.mu_line_zero
#print axioms NCIHeight4.Block.actual_admissibility
#print axioms NCIHeight4.residual_tree
#print axioms NCIHeight4.no_winning_tree
#print axioms NCIHeight4.Family.familyDaPushforward
#print axioms NCIHeight4.Family.no_family_expression

variable {α : Type}

/-- Negative control: a plus node with identical principal leaves cannot pass
    the original disjointness guard, even if both leaves are allowed. -/
theorem duplicate_principal_rejected (P0 : FiniteBoundedPoset α)
    (mu : α → Int) (v : α) :
    ¬ ∃ s : α → Bool, DaEvaluates P0 mu (.plus (.principal v) (.principal v)) s := by
  rintro ⟨s,h⟩
  cases h with
  | plus hl hr guard =>
    cases hl
    cases hr
    have hb := guard v (P0.refl v)
    change P0.leB v v = false at hb
    rw [P0.refl v] at hb
    contradiction

/-- Negative control: complement of a nonempty principal out of the empty
    family is not a legal subset difference. -/
theorem subtract_principal_from_empty_rejected (P0 : FiniteBoundedPoset α)
    (mu : α → Int) (v : α) :
    ¬ ∃ s : α → Bool, DaEvaluates P0 mu (.minus .empty (.principal v)) s := by
  rintro ⟨s,h⟩
  cases h with
  | minus hl hr guard =>
    cases hl
    cases hr
    have hb := guard v (P0.refl v)
    contradiction

variable {X L : Type} [Fintype X] [DecidableEq X] (G : PlaneSupports X L)

/-- Negative control: any other cardinality of selected pairs cannot make
    the line have Möbius zero. This checks the exact numerical assumption. -/
theorem incorrect_pair_count_not_zero (mu : Closed G → Int) (hm : Mobius (P G) mu)
    (l : L) (hcount : (G.pairs l).card ≠ G.p-1) : mu (lineNode G l) ≠ 0 := by
  classical
  have hn := (nonempty_ne_top G (lineNode G l)).mp (by
    apply Finset.card_pos.mp
    change 0<(G.line l).card
    rw [G.line_card l]
    have := G.p_large
    omega)
  have htop : topNode G ∉ pointNodes G (G.line l) ∪ pairNodes G l := by
    simp [top_not_pointNodes G,top_not_pairNodes G]
  rw [recurrence_upper G mu hm _ hn,upper_line,Finset.sum_insert htop,
    Finset.sum_union (point_pair_disjoint G l),sum_points G mu hm,sum_pairs G mu hm,
    G.line_card l]
  change -(mu (P G).top + (-(G.p:Int) + ((G.pairs l).card:Int))) ≠ 0
  rw [hm.1]
  have hp := G.p_large
  omega

/-- Tiny exact boundary tests; no solver or native oracle. -/
example : 48*0 ≤ 48+2256*(if 2≤0 ∧ 0≤47 then 1 else 0)+0*0 := by decide
example : 48*1 ≤ 48+2256*(if 2≤1 ∧ 1≤47 then 1 else 0)+1*1 := by decide
example : 48*2 ≤ 48+2256*(if 2≤2 ∧ 2≤47 then 1 else 0)+2*2 := by decide
example : 48*47 ≤ 48+2256*(if 2≤47 ∧ 47≤47 then 1 else 0)+47*47 := by decide
example : 48*48 ≤ 48+2256*(if 2≤48 ∧ 48≤47 then 1 else 0)+48*48 := by decide
example : ¬ (4*47*449 ≥ 100003) := by decide
example : (449:Nat).choose 2 = 100576 := by rw [Nat.choose_two_right]

#print axioms duplicate_principal_rejected
#print axioms subtract_principal_from_empty_rejected
#print axioms incorrect_pair_count_not_zero
end NCIHeight4.Audit
