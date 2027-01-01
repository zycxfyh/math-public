import OPL181ExpandedConcreteIDs
import OPL181ExpandedLength

namespace OPL181

theorem shared_interior_chain (c d : ChainIndex) (j k : Nat) (i : Fin 174)
    (h1 : chainVertex c j=Sum.inr i) (h2 : chainVertex d k=Sum.inr i) : c=d := by
  obtain ⟨l,hl,_,he⟩ := chainVertex_interior_cases c j i h1
  have h2' : chainVertex d k=Sum.inr (interiorID c l hl) := by
    rw [he]
    exact h2
  exact (chainVertex_interior_unique d c k l hl h2').1.symm

/-- A chain edge with two core endpoints has exactly one step and is a
    core row. There are no arm edges or longer-chain shortcuts of this form. -/
theorem chainUnit_both_core (c : ChainIndex) (j : Nat) (u v : Vertex)
    (hj : j<chainLen c)
    (hu : chainVertex c j=Sum.inl u) (hv : chainVertex c (j+1)=Sum.inl v) :
    j=0 ∧ chainLen c=1 ∧ c.val<26 ∧
    (chainSpec c).first=u ∧ (chainSpec c).last=some v := by
  rcases chainVertex_core_cases c j u (by omega) hu with ⟨hju,hfirst⟩|⟨hju,hfirst⟩
  · rcases chainVertex_core_cases c (j+1) v (by omega) hv with ⟨hkv,hlast⟩|⟨hkv,hlast⟩
    · omega
    · have hc : c.val<26 := by
        by_contra hn
        rw [chain_arm_spec c hn] at hlast
        contradiction
      exact ⟨hju,by omega,hc,hfirst,hlast⟩
  · omega

def SameUnitPair (c d : ChainIndex) (j k : Nat) : Prop :=
  (chainVertex c j=chainVertex d k ∧
    chainVertex c (j+1)=chainVertex d (k+1)) ∨
  (chainVertex c j=chainVertex d (k+1) ∧
    chainVertex c (j+1)=chainVertex d k)

/-- Unordered unit edge equality first forces equality of chains:
    an interior tag determines its chain; a direct core-core edge
    is an ordered row of weight one from the duplicate-free row list. -/
theorem unitPair_chain_unique (c d : ChainIndex) (j k : Nat)
    (hj : j<chainLen c) (hk : k<chainLen d) (h : SameUnitPair c d j k) : c=d := by
  cases hu : chainVertex c j with
  | inr i =>
    rcases h with hh|hh
    · exact shared_interior_chain c d j k i hu (by simpa [hu] using hh.1.symm)
    · exact shared_interior_chain c d j (k+1) i hu (by simpa [hu] using hh.1.symm)
  | inl u =>
    cases hv : chainVertex c (j+1) with
    | inr i =>
      rcases h with hh|hh
      · exact shared_interior_chain c d (j+1) (k+1) i hv (by simpa [hv] using hh.2.symm)
      · exact shared_interior_chain c d (j+1) k i hv (by simpa [hv] using hh.2.symm)
    | inl v =>
      obtain ⟨_,_,hc,hcu,hcv⟩ := chainUnit_both_core c j u v hj hu hv
      rcases h with hh|hh
      · obtain ⟨_,_,hd,hdu,hdv⟩ := chainUnit_both_core d k u v hk
          (by simpa [hu] using hh.1.symm) (by simpa [hv] using hh.2.symm)
        exact coreChain_endpoints_unique c d hc hd (hcu.trans hdu.symm) (hcv.trans hdv.symm)
      · obtain ⟨_,_,hd,hdv,hdu⟩ := chainUnit_both_core d k v u hk
          (by simpa [hv] using hh.2.symm) (by simpa [hu] using hh.1.symm)
        have horder := (coreChain_facts c hc u v hcu hcv).1
        have horder' := (coreChain_facts d hd v u hdv hdu).1
        omega

theorem unitPair_address_unique (c d : ChainIndex) (j k : Nat)
    (hj : j<chainLen c) (hk : k<chainLen d) (h : SameUnitPair c d j k) :
    c=d ∧ j=k := by
  have he := unitPair_chain_unique c d j k hj hk h
  subst d
  rcases h with h|h
  · exact ⟨rfl,chainVertex_injective c j k (by omega) (by omega) h.1⟩
  · have h1 := chainVertex_injective c j (k+1) (by omega) (by omega) h.1
    have h2 := chainVertex_injective c (j+1) k (by omega) (by omega) h.2
    omega

/-- Actual unordered edges have unique chain addresses. Together with
    the covered, injective Fin124/Fin76 slot functions this gives exactly
    the two concrete indexed edge classes, rather than repeated rows. -/
theorem unitEdge_address_unique (c d : ChainIndex) (j k : Nat)
    (u v : ExpandedVertex) (h : UnitEdge c j u v) (h' : UnitEdge d k u v) :
    c=d ∧ j=k := by
  apply unitPair_address_unique c d j k h.1 h'.1
  rcases h.2 with h|h <;> rcases h'.2 with h'|h'
  · exact Or.inl ⟨h.1.symm.trans h'.1,h.2.symm.trans h'.2⟩
  · exact Or.inr ⟨h.1.symm.trans h'.1,h.2.symm.trans h'.2⟩
  · exact Or.inr ⟨h.2.symm.trans h'.2,h.1.symm.trans h'.1⟩
  · exact Or.inl ⟨h.2.symm.trans h'.2,h.1.symm.trans h'.1⟩

theorem concrete_no_arm_short (p : List ExpandedVertex)
    (hn : p.Nodup) (hc : p.IsChain coreUnitAdj) :
    goodLength (projectCore p) (p.length-1) :=
  projected_length_good
    (no_arm_projected_short coreUnitAdj coreID coreID_collision p hn hc)

end OPL181
