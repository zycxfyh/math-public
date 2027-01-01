import OPL181ExpandedUnitUniq

namespace OPL181

abbrev UnitAddress := {p : ChainIndex × Nat // p.2<chainLen p.1}
abbrev CoreUnitAddress := {p : ChainIndex × Nat // p.1.val<26 ∧ p.2<chainLen p.1}
abbrev ArmUnitAddress := {p : ChainIndex × Nat // 26≤p.1.val ∧ p.2<chainLen p.1}

def addressSlot (p : UnitAddress) : Fin 200 :=
  ⟨unitCode p.1.1 p.1.2,unitCode_lt _ _ p.2⟩

theorem addressSlot_bijective : Function.Bijective addressSlot := by
  constructor
  · intro p q h
    have hu := unitCode_unique p.1.1 q.1.1 p.1.2 q.1.2 p.2 q.2 (congrArg Fin.val h)
    exact Subtype.ext (Prod.ext hu.1 hu.2)
  · intro q
    obtain ⟨i,hi,j,hj,he⟩ := prefixSlot_cover chainStepsAt 29 q.val
      (by rw [unit_total]; exact q.isLt)
    let c : ChainIndex := ⟨i,hi⟩
    have h : j<chainLen c := by simpa [c,chainStepsAt,hi] using hj
    exact ⟨⟨(c,j),h⟩,Fin.ext he.symm⟩

def coreAddressSlot (p : CoreUnitAddress) : Fin 124 :=
  coreUnitSlot p.1.1 p.1.2 p.2.1 p.2.2

def armAddressSlot (p : ArmUnitAddress) : Fin 76 :=
  armUnitSlot p.1.1 p.1.2 p.2.1 p.2.2

noncomputable def coreAddressEquiv : CoreUnitAddress ≃ Fin 124 :=
  Equiv.ofBijective coreAddressSlot (by
    constructor
    · intro p q h
      have hu := coreUnitSlot_unique p.1.1 q.1.1 p.1.2 q.1.2
        p.2.1 q.2.1 p.2.2 q.2.2 h
      exact Subtype.ext (Prod.ext hu.1 hu.2)
    · intro q
      obtain ⟨c,j,hc,hj,he⟩ := coreUnitSlot_cover q
      exact ⟨⟨(c,j),hc,hj⟩,he⟩)

noncomputable def armAddressEquiv : ArmUnitAddress ≃ Fin 76 :=
  Equiv.ofBijective armAddressSlot (by
    constructor
    · intro p q h
      have hu := armUnitSlot_unique p.1.1 q.1.1 p.1.2 q.1.2
        p.2.1 q.2.1 p.2.2 q.2.2 h
      exact Subtype.ext (Prod.ext hu.1 hu.2)
    · intro q
      obtain ⟨c,j,hc,hj,he⟩ := armUnitSlot_cover q
      exact ⟨⟨(c,j),hc,hj⟩,he⟩)

def addressEdge (p : UnitAddress) : ↥expandedGraph.edgeSet :=
  ⟨s(chainVertex p.1.1 p.1.2,chainVertex p.1.1 (p.1.2+1)),
    by
      change expandedAdj (chainVertex p.1.1 p.1.2) (chainVertex p.1.1 (p.1.2+1))
      exact ⟨p.1.1,p.1.2,p.2,Or.inl ⟨rfl,rfl⟩⟩⟩

theorem addressEdge_bijective : Function.Bijective addressEdge := by
  constructor
  · intro p q h
    have he : s(chainVertex p.1.1 p.1.2,chainVertex p.1.1 (p.1.2+1)) =
        s(chainVertex q.1.1 q.1.2,chainVertex q.1.1 (q.1.2+1)) := congrArg Subtype.val h
    have hu := unitPair_address_unique p.1.1 q.1.1 p.1.2 q.1.2
      p.2 q.2 (Sym2.eq_iff.mp he)
    exact Subtype.ext (Prod.ext hu.1 hu.2)
  · intro e
    obtain ⟨⟨u,v⟩,he⟩ := Sym2.mk_surjective e.val
    change s(u,v)=e.val at he
    have hm : s(u,v)∈expandedGraph.edgeSet := by
      rw [he]
      exact e.property
    have hadj : expandedAdj u v := hm
    obtain ⟨c,j,hj,hpair⟩ := hadj
    refine ⟨⟨(c,j),hj⟩,Subtype.ext ?_⟩
    change s(chainVertex c j,chainVertex c (j+1))=e.val
    rw [← he]
    rcases hpair with h|h
    · exact Sym2.eq_iff.mpr (Or.inl ⟨h.1.symm,h.2.symm⟩)
    · exact Sym2.eq_iff.mpr (Or.inr ⟨h.2.symm,h.1.symm⟩)

noncomputable def expandedEdgeEquiv : ↥expandedGraph.edgeSet ≃ Fin 200 :=
  (Equiv.ofBijective addressEdge addressEdge_bijective).symm.trans
    (Equiv.ofBijective addressSlot addressSlot_bijective)

noncomputable def expandedEdgeFintype : Fintype ↥expandedGraph.edgeSet :=
  Fintype.ofEquiv (Fin 200) expandedEdgeEquiv.symm

/-- Exact edge cardinality of the actual native SimpleGraph edge set. -/
theorem expanded_edge_card :
    @Fintype.card ↥expandedGraph.edgeSet expandedEdgeFintype=200 := by
  letI := expandedEdgeFintype
  rw [Fintype.card_congr expandedEdgeEquiv,Fintype.card_fin]

end OPL181
