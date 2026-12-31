import FCSullivanLocalAudit
namespace FCSullivanFresh
open FCSullivanLocal

/-- Direct literal positive orientation: the distance from the out-index
    o to the in-index i, not the reverse. -/
theorem mixed_literal {L : Nat} (hL : 3 ≤ L)
    (O I : Finset (Fin L)) (hO : O.Nonempty) (hI : I.Nonempty)
    (h : ∀ i ∈ I, ∀ o ∈ O,
      L - 2 ≤ (if o.val ≤ i.val then i.val - o.val else L + i.val - o.val)) :
    O.card + I.card ≤ 3 :=
  cycle_mixed_card hL O I hO hI h

theorem missing_budget_literal {W : Type*} [DecidableEq W]
    (C X Y : Finset W) (hC : 7 ≤ C.card) (hX : X ⊆ C) (hY : Y ⊆ C)
    (hx : C.card - 3 ≤ X.card) (hy : C.card - 3 ≤ Y.card) :
    ¬ Disjoint X Y :=
  two_large_missing_impossible C X Y hC hX hY hx hy

theorem no_reverse_literal {W V : Type*}
    (R : V → V → Prop) (s : W → W) (c : W → V)
    (horbit : ∀ i j, Relation.ReflTransGen (fun v w => s v = w) i j)
    (hc : ∀ i, R (c i) (c (s i)))
    (h3 : ∀ a b d, R a b → R b d → R d a → False)
    (h4 : ∀ a b d e, R a b → R b d → R d e → R e a → False)
    (a b : V) (ha : ∃ i, R a (c i)) (hb : ∃ i, R (c i) b)
    (hcover : ∀ i, R a (c i) ∨ R (c i) b) : ¬ R b a :=
  no_backward_exterior_edge R s c horbit hc h3 h4 a b ha hb hcover

theorem arbitrary_paths_literal {V : Type*} (R : V → V → Prop) (level : V → Nat)
    (hmono : ∀ x y, R x y → level x ≤ level y) (a b : V)
    (hab : Relation.ReflTransGen R a b) (hba : Relation.ReflTransGen R b a) :
    level a = level b :=
  mutual_reach_equal_level R level hmono hab hba

theorem six_boundary_literal :
    Disjoint ({3,4,5} : Finset (Fin 6)) ({0,1,2} : Finset (Fin 6)) ∧
    ({3,4,5} : Finset (Fin 6)).card = 3 ∧ ({0,1,2} : Finset (Fin 6)).card = 3 := by
  decide +kernel

#print axioms FCSullivanLocal.mixed_card_le_three
#print axioms FCSullivanLocal.mixed_missing_lower
#print axioms FCSullivanLocal.spare_after_mixed
#print axioms FCSullivanLocal.two_large_missing_impossible
#print axioms FCSullivanLocal.window_has_neighbor
#print axioms FCSullivanLocal.prev_next
#print axioms FCSullivanLocal.next_prev
#print axioms FCSullivanLocal.cycle_no_period_two
#print axioms FCSullivanLocal.long_distance_two_successors
#print axioms FCSullivanLocal.cycle_mixed_card
#print axioms FCSullivanLocal.cyclic_boundary
#print axioms FCSullivanLocal.no_backward_exterior_edge
#print axioms FCSullivanLocal.reach_level_mono
#print axioms FCSullivanLocal.mutual_reach_equal_level
#print axioms FCSullivanLocal.impossible_mixed_cross
#print axioms FCSullivanLocal.six_missing_disjoint
#print axioms FCSullivanLocal.six_missing_sizes
#print axioms FCSullivanLocal.cycle7_cap
#print axioms FCSullivanLocal.cycle6_two_cap
#print axioms FCSullivanLocal.cycle6_two_real_missing
#print axioms FCSullivanFresh.mixed_literal
#print axioms FCSullivanFresh.missing_budget_literal
#print axioms FCSullivanFresh.no_reverse_literal
#print axioms FCSullivanFresh.arbitrary_paths_literal
#print axioms FCSullivanFresh.six_boundary_literal
end FCSullivanFresh
