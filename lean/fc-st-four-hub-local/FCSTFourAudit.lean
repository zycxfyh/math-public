/- STATIC positive controls and axiom audit; no claim of native pass. -/
import FCSTFourGraph

namespace FCSTFour

def sampleRoute : List Token :=
  [.inl 0,.inr 0,.inl 2,.inl 1,.inr 1,.inl 3,.inl 4,.inl 5,.inl 6,.inl 7]

theorem sample_route_valid : RouteOK (word8 0 1 2 3 0 1) sampleRoute := by decide +kernel
theorem sample_route_renamed_invalid :
    ¬ RouteOK (word8 2 3 0 1 2 3) sampleRoute := by decide +kernel
theorem sample_hub_alias :
    key (word8 0 1 2 3 0 1) (.inr 0) =
      key (word8 0 1 2 3 0 1) (.inr 2) := by decide +kernel

/-- Independent literal statement consumer, with a more convenient
    injectivity premise on all four names. -/
theorem literal_graph_consumer {V : Type*} (G : SimpleGraph V)
    (p : Fin 8 → V) (hubs : Fin 4 → V) (w : Fin 8 → Fin 4)
    (hp : Function.Injective p) (hhubs : Function.Injective hubs)
    (hdisj : ∀ i j, p i ≠ hubs j)
    (hpath : ∀ i : Fin 7, G.Adj (p i.castSucc) (p i.succ))
    (hattach : ∀ i, G.Adj (p i) (hubs (w i)))
    (hne : ∀ i : Fin 7, w i.castSucc ≠ w i.succ) :
    ∃ Q : G.Walk (p 0) (p 7), Q.IsPath ∧ 7 < Q.length ∧
      ∀ x ∈ Q.support, (∃ i, x=p i) ∨ (∃ i, x=hubs (w i)) :=
  four_hub_native_detour G p hubs w hp (fun i j => hdisj i (w j))
    (fun _ _ h => hhubs h) hpath hattach hne

#print axioms normalize_pair
#print axioms word8_represent
#print axioms route_pull
#print axioms template_count
#print axioms covered_third_zero
#print axioms covered_third_two
#print axioms covered_third_three
#print axioms covered_normalized
#print axioms four_hub_word_detour
#print axioms interp_key_reflect
#print axioms consecutive_adj
#print axioms interp_adj
#print axioms four_hub_list_detour
#print axioms four_hub_native_detour
#print axioms sample_route_valid
#print axioms sample_route_renamed_invalid
#print axioms sample_hub_alias
#print axioms literal_graph_consumer

end FCSTFour
