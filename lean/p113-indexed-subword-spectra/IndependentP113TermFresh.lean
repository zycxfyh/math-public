import P113GlobalTwoExactAudit

open P113Ternary P113Ternary.OriginalBh
#check original_order1
#check original_order2_onset_four
#check original_order3
#check original_global_order_two_exact
#check P113ModTwoTriple.maltsev_triple_good_modulus

example : ∃ t:Tm 3, GlobalModSym t (@P113Ternary.OriginalBh.m 3) (eO:B 3) 2 2 :=
  (original_global_order_two_exact (h:=3) (r:=3) (N:=2)
    (by decide) (by decide) (by decide)).mpr (by decide)
example : ¬∃ t:Tm 3, GlobalModSym t (@P113Ternary.OriginalBh.m 3) (eO:B 3) 2 3 := by
  intro he
  have hh := (original_global_order_two_exact (h:=3) (r:=3) (N:=3)
    (by decide) (by decide) (by decide)).mp he
  omega
example : ¬∃ t:Tm 5, GlobalModSym t (@P113Ternary.OriginalBh.m 3) (eO:B 3) 2 4 := by
  intro he
  have hh := (original_global_order_two_exact (h:=3) (r:=5) (N:=4)
    (by decide) (by decide) (by decide)).mp he
  omega
example : ∃ t:Tm 2, GlobalModSym t (@P113Ternary.OriginalBh.m 3) (eO:B 3) 2 3 :=
  (original_global_order_two_exact (h:=3) (r:=2) (N:=3)
    (by decide) (by decide) (by decide)).mpr (by decide)

#print axioms P113ModTwoTriple.maltsev_triple_good_modulus
#print axioms P113ModTwoTriple.maltsev_triple_mod_two
#print axioms P113ModTwoTriple.triple_perm
#print axioms P113Ternary.OriginalBh.fixed_iff
#print axioms P113Ternary.OriginalBh.maltsev_left
#print axioms P113Ternary.OriginalBh.maltsev_right
#print axioms P113Ternary.OriginalBh.nu_eq_height
#print axioms P113Ternary.OriginalBh.sigma_commutes
#print axioms P113Ternary.Tm.coeff_sum
#print axioms P113Ternary.basic_global_three
#print axioms P113Ternary.bh3_distinct_letters
#print axioms P113Ternary.bh3_projection_control
#print axioms P113Ternary.bool_mod_two_trade
#print axioms P113Ternary.five_extra_observation
#print axioms P113Ternary.five_global_total_even
#print axioms P113Ternary.five_linear_counter
#print axioms P113Ternary.five_total_odd
#print axioms P113Ternary.no_order1_term
#print axioms P113Ternary.no_order2_term
#print axioms P113Ternary.no_order2_term_five
#print axioms P113Ternary.no_order3_term
#print axioms P113Ternary.no_three_mod_three
#print axioms P113Ternary.observations_from_global
#print axioms P113Ternary.order_one_total_even
#print axioms P113Ternary.order_two_four_even
#print axioms P113Ternary.order_two_total_even
#print axioms P113Ternary.original_global_order_two_exact
#print axioms P113Ternary.original_order1
#print axioms P113Ternary.original_order2
#print axioms P113Ternary.original_order2_onset_four
#print axioms P113Ternary.original_order3
#print axioms P113Ternary.sym_deck_map
#print axioms P113Ternary.trade_deck_perm
