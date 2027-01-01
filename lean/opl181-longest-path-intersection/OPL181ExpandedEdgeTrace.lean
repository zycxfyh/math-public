import OPL181Enum

namespace OPL181

variable {T E : Type*}

/-- The ID of each traversed undirected edge, in actual path order. -/
def edgeTrace (id : T → T → E) : List T → List E
  | [] => []
  | [_] => []
  | a::b::r => id a b :: edgeTrace id (b::r)

theorem edgeTrace_length (id : T → T → E) : ∀ p : List T,
    (edgeTrace id p).length = p.length-1
  | [] => rfl
  | [_] => rfl
  | a::b::r => by
    simp only [edgeTrace,List.length_cons,edgeTrace_length]
    omega

theorem edgeTrace_mem (id : T → T → E) (R : T → T → Prop) :
    ∀ (p : List T) (e : E), p.IsChain R → e ∈ edgeTrace id p →
    ∃ a ∈ p, ∃ b ∈ p, R a b ∧ id a b=e
  | [], _, _, he => by simp [edgeTrace] at he
  | [_], _, _, he => by simp [edgeTrace] at he
  | a::b::r, e, hc, he => by
    have hp := List.isChain_cons_cons.mp hc
    rw [edgeTrace,List.mem_cons] at he
    rcases he with h|h
    · exact ⟨a,by simp,b,by simp,hp.1,h.symm⟩
    · obtain ⟨c,hc,d,hd,hcd,heq⟩ := edgeTrace_mem id R (b::r) e hp.2 h
      exact ⟨c,List.mem_cons_of_mem _ hc,d,List.mem_cons_of_mem _ hd,hcd,heq⟩

/-- If equality of legal edge IDs forces the first endpoint of the first
    edge to be an endpoint of the second, a simple path has no repeated ID.
    This applies in particular to injectively indexed undirected unit edges. -/
theorem edgeTrace_nodup (id : T → T → E) (R : T → T → Prop)
    (hcollision : ∀ a b c d : T, R a b → R c d →
      id a b = id c d → a = c ∨ a = d) :
    ∀ p : List T, p.Nodup → p.IsChain R → (edgeTrace id p).Nodup
  | [], _, _ => List.nodup_nil
  | [_], _, _ => List.nodup_nil
  | a::b::r, hn, hc => by
    have hp := List.isChain_cons_cons.mp hc
    have ht := List.nodup_cons.mp hn
    rw [edgeTrace]
    apply List.nodup_cons.mpr
    refine ⟨?_,edgeTrace_nodup id R hcollision (b::r) ht.2 hp.2⟩
    intro hm
    obtain ⟨c,hc,d,hd,hcd,heq⟩ :=
      edgeTrace_mem id R (b::r) (id a b) hp.2 hm
    rcases hcollision a b c d hp.1 hcd heq.symm with h|h
    · exact ht.1 (h.symm ▸ hc)
    · exact ht.1 (h.symm ▸ hd)

/-- A simple path in a graph whose legal edges occupy at most W distinct
    undirected IDs has at most W edges. No enumeration of paths is needed. -/
theorem edgeTrace_bound (W : Nat) (id : T → T → Fin W) (R : T → T → Prop)
    (hcollision : ∀ a b c d : T, R a b → R c d →
      id a b = id c d → a = c ∨ a = d)
    (p : List T) (hn : p.Nodup) (hc : p.IsChain R) :
    p.length-1 ≤ W := by
  have hn' := edgeTrace_nodup id R hcollision p hn hc
  have h := Finset.card_le_card (Finset.subset_univ (edgeTrace id p).toFinset)
  rw [List.toFinset_card_of_nodup hn',Finset.card_univ,Fintype.card_fin,
    edgeTrace_length] at h
  exact h

end OPL181
