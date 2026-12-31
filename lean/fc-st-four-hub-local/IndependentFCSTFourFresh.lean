import FCSTFourAudit

open FCSTFour
namespace IndependentFCSTFourFresh

theorem literal_local {V : Type*} (G : SimpleGraph V)
    (p : Fin 8 → V) (hubs : Fin 4 → V) (w : Fin 8 → Fin 4)
    (hp : Function.Injective p)
    (hdisj : ∀ i j, p i ≠ hubs (w j))
    (hident : ∀ i j, hubs (w i)=hubs (w j) → w i=w j)
    (hpath : ∀ i : Fin 7, G.Adj (p i.castSucc) (p i.succ))
    (hattach : ∀ i, G.Adj (p i) (hubs (w i)))
    (hne : ∀ i : Fin 7, w i.castSucc ≠ w i.succ) :
    ∃ Q : G.Walk (p 0) (p 7), Q.IsPath ∧ 7 < Q.length ∧
      ∀ x ∈ Q.support, (∃ i, x=p i) ∨ (∃ i, x=hubs (w i)) :=
  four_hub_native_detour G p hubs w hp hdisj hident hpath hattach hne

#print axioms FCSTFour.normalize_pair
#print axioms FCSTFour.word8_represent
#print axioms FCSTFour.key_comp
#print axioms FCSTFour.token_adj_pull
#print axioms FCSTFour.route_pull
#print axioms FCSTFour.template_count
#print axioms FCSTFour.fin4_values
#print axioms FCSTFour.no_same_middle
#print axioms FCSTFour.covered_01
#print axioms FCSTFour.covered_02
#print axioms FCSTFour.covered_03
#print axioms FCSTFour.covered_20
#print axioms FCSTFour.covered_21
#print axioms FCSTFour.covered_23
#print axioms FCSTFour.covered_30
#print axioms FCSTFour.covered_31
#print axioms FCSTFour.covered_32
#print axioms FCSTFour.covered_third_zero
#print axioms FCSTFour.covered_third_two
#print axioms FCSTFour.covered_third_three
#print axioms FCSTFour.covered_normalized
#print axioms FCSTFour.four_hub_word_detour
#print axioms FCSTFour.interp_key_reflect
#print axioms FCSTFour.consecutive_adj
#print axioms FCSTFour.interp_adj
#print axioms FCSTFour.four_hub_list_detour
#print axioms FCSTFour.four_hub_native_detour
#print axioms FCSTFour.sample_route_valid
#print axioms FCSTFour.sample_route_renamed_invalid
#print axioms FCSTFour.sample_hub_alias
#print axioms FCSTFour.literal_graph_consumer
#print axioms literal_local

end IndependentFCSTFourFresh
