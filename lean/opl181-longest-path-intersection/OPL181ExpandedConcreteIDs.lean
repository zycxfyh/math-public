import OPL181ExpandedConcreteAdj

namespace OPL181

def unitCode (c : ChainIndex) (j : Nat) : Nat := unitOffset c+j

theorem unitCode_unique (c d : ChainIndex) (j k : Nat)
    (hj : j<chainLen c) (hk : k<chainLen d) (h : unitCode c j=unitCode d k) :
    c=d ∧ j=k := by
  have hu := prefixSlot_unique chainStepsAt c.val d.val j k
    (by simpa using hj) (by simpa using hk) h
  exact ⟨Fin.ext hu.1,hu.2⟩

theorem unitCode_lt (c : ChainIndex) (j : Nat) (hj : j<chainLen c) :
    unitCode c j<200 := by
  have h := prefixSlot_lt chainStepsAt c.val 29 j c.isLt (by simpa using hj)
  rw [unit_total] at h
  exact h

theorem coreUnitCode_lt (c : ChainIndex) (j : Nat)
    (hc : c.val<26) (hj : j<chainLen c) : unitCode c j<124 := by
  have h := prefixSlot_lt chainStepsAt c.val 26 j hc (by simpa using hj)
  rw [coreUnit_total] at h
  exact h

theorem armUnitCode_ge (c : ChainIndex) (j : Nat) (hc : 26≤c.val) :
    124≤unitCode c j := by
  have h := prefixSlots_mono chainStepsAt 26 c.val hc
  rw [coreUnit_total] at h
  change 124≤unitOffset c at h
  unfold unitCode
  omega

def coreUnitSlot (c : ChainIndex) (j : Nat) (hc : c.val<26) (hj : j<chainLen c) :
    Fin 124 := ⟨unitCode c j, coreUnitCode_lt c j hc hj⟩

def armUnitSlot (c : ChainIndex) (j : Nat) (hc : 26≤c.val) (hj : j<chainLen c) :
    Fin 76 := ⟨unitCode c j-124,by
      have h := unitCode_lt c j hj
      omega⟩

theorem coreUnitSlot_unique (c d : ChainIndex) (j k : Nat)
    (hc : c.val<26) (hd : d.val<26) (hj : j<chainLen c) (hk : k<chainLen d)
    (h : coreUnitSlot c j hc hj=coreUnitSlot d k hd hk) : c=d ∧ j=k :=
  unitCode_unique c d j k hj hk (congrArg Fin.val h)

theorem armUnitSlot_unique (c d : ChainIndex) (j k : Nat)
    (hc : 26≤c.val) (hd : 26≤d.val) (hj : j<chainLen c) (hk : k<chainLen d)
    (h : armUnitSlot c j hc hj=armUnitSlot d k hd hk) : c=d ∧ j=k := by
  have hv := congrArg (fun z : Fin 76 => z.val) h
  change unitCode c j-124=unitCode d k-124 at hv
  have h1 := armUnitCode_ge c j hc
  have h2 := armUnitCode_ge d k hd
  exact unitCode_unique c d j k hj hk (by omega)

theorem coreUnitSlot_cover (q : Fin 124) :
    ∃ c : ChainIndex, ∃ j : Nat, ∃ hc : c.val<26, ∃ hj : j<chainLen c,
      coreUnitSlot c j hc hj=q := by
  obtain ⟨i,hi,j,hj,he⟩ := prefixSlot_cover chainStepsAt 26 q.val
    (by rw [coreUnit_total]; exact q.isLt)
  let c : ChainIndex := ⟨i,by omega⟩
  have hh : j<chainLen c := by
    have hi' : i<29 := by omega
    simpa [c,chainStepsAt,hi'] using hj
  exact ⟨c,j,hi,hh,Fin.ext he.symm⟩

theorem armUnitSlot_cover (q : Fin 76) :
    ∃ c : ChainIndex, ∃ j : Nat, ∃ hc : 26≤c.val, ∃ hj : j<chainLen c,
      armUnitSlot c j hc hj=q := by
  obtain ⟨i,hi,j,hj,he⟩ := prefixSlot_cover chainStepsAt 29 (124+q.val)
    (by rw [unit_total]; have h:=q.isLt; omega)
  let c : ChainIndex := ⟨i,hi⟩
  have hh : j<chainLen c := by simpa [c,chainStepsAt,hi] using hj
  have he' : 124+q.val=unitCode c j := he
  have hc : 26≤c.val := by
    by_contra hn
    have hlt := coreUnitCode_lt c j (by omega) hh
    omega
  refine ⟨c,j,hc,hh,Fin.ext ?_⟩
  change unitCode c j-124=q.val
  omega

/-- A valid core edge has a slot in Fin124. Slot equality forces the same
    chain and coordinate, sufficient to consume the generic EdgeTrace bound. -/
def CoreIDRel (u v : ExpandedVertex) (q : Fin 124) : Prop :=
  ∃ c : ChainIndex, ∃ j : Nat, ∃ hc : c.val<26, ∃ hj : j<chainLen c,
    UnitEdge c j u v ∧ coreUnitSlot c j hc hj=q

theorem core_adj_index (u v : ExpandedVertex) (h : coreUnitAdj u v) :
    ∃ q : Fin 124, CoreIDRel u v q := by
  obtain ⟨c,j,hc,h⟩ := h
  have hj : j<chainLen c := h.1
  exact ⟨coreUnitSlot c j hc hj,c,j,hc,hj,h,rfl⟩

noncomputable def coreID (u v : ExpandedVertex) : Fin 124 := by
  classical
  exact if h : ∃ q : Fin 124, CoreIDRel u v q then Classical.choose h else 0

theorem coreID_rel (u v : ExpandedVertex) (h : coreUnitAdj u v) :
    CoreIDRel u v (coreID u v) := by
  classical
  unfold coreID
  rw [dif_pos (core_adj_index u v h)]
  exact Classical.choose_spec (core_adj_index u v h)

theorem coreID_collision (u v a b : ExpandedVertex)
    (hu : coreUnitAdj u v) (ha : coreUnitAdj a b)
    (he : coreID u v=coreID a b) : u=a ∨ u=b := by
  obtain ⟨c,j,hc,hj,hu',he1⟩ := coreID_rel u v hu
  obtain ⟨d,k,hd,hk,ha',he2⟩ := coreID_rel a b ha
  obtain ⟨hcd,hjk⟩ := coreUnitSlot_unique c d j k hc hd hj hk
    (he1.trans (he.trans he2.symm))
  subst d
  subst k
  rcases hu'.2 with h|h <;> rcases ha'.2 with h'|h'
  · exact Or.inl (h.1.trans h'.1.symm)
  · exact Or.inr (h.1.trans h'.2.symm)
  · exact Or.inr (h.1.trans h'.2.symm)
  · exact Or.inl (h.1.trans h'.1.symm)

end OPL181
