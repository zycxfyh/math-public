import OPL181ExpandedChainData

namespace OPL181

/-- Exact disjoint tag for the k-th interior position, zero-based. -/
def interiorID (c : ChainIndex) (k : Nat) (hk : k<interiorCount c) : Fin 174 :=
  ⟨interiorOffset c+k,by
    have h := prefixSlot_lt chainInteriorAt c.val 29 k c.isLt (by simpa using hk)
    rw [interior_total] at h
    exact h⟩

theorem interiorID_unique (c d : ChainIndex) (k l : Nat)
    (hk : k<interiorCount c) (hl : l<interiorCount d)
    (h : interiorID c k hk=interiorID d l hl) : c=d ∧ k=l := by
  have hval : interiorOffset c+k=interiorOffset d+l := congrArg Fin.val h
  have hu := prefixSlot_unique chainInteriorAt c.val d.val k l
    (by simpa using hk) (by simpa using hl) hval
  exact ⟨Fin.ext hu.1,hu.2⟩

theorem interiorID_cover (v : Fin 174) :
    ∃ c : ChainIndex, ∃ k : Nat, ∃ hk : k<interiorCount c,
      interiorID c k hk=v := by
  obtain ⟨i,hi,k,hk,he⟩ := prefixSlot_cover chainInteriorAt 29 v.val
    (by rw [interior_total]; exact v.isLt)
  let c : ChainIndex := ⟨i,hi⟩
  have hk' : k<interiorCount c := by
    simpa [c,chainInteriorAt,hi] using hk
  refine ⟨c,k,hk',Fin.ext ?_⟩
  exact he.symm

/-- Valid coordinates are 0,...,chainLen c. Coordinate 0 is its core
    attachment. Core chains end in another core point; arms end in a tag.
    The total definition outside the valid coordinate range is immaterial. -/
def chainVertex (c : ChainIndex) (j : Nat) : ExpandedVertex :=
  if j=0 then Sum.inl (chainSpec c).first
  else if h : j-1<interiorCount c then
    Sum.inr (interiorID c (j-1) h)
  else Sum.inl ((chainSpec c).last.getD (chainSpec c).first)

@[simp] theorem chainVertex_start (c : ChainIndex) :
    chainVertex c 0=Sum.inl (chainSpec c).first := by simp [chainVertex]

theorem chainVertex_interior (c : ChainIndex) (k : Nat) (hk : k<interiorCount c) :
    chainVertex c (k+1)=Sum.inr (interiorID c k hk) := by
  simp [chainVertex,hk]

theorem chainVertex_end (c : ChainIndex) (v : Vertex) (he : (chainSpec c).last=some v) :
    chainVertex c (chainLen c)=Sum.inl v := by
  have hp := chain_len_pos c
  have hzero : chainLen c≠0 := by omega
  have hn : ¬chainLen c-1<interiorCount c := by
    simp [interiorCount,he]
  simp [chainVertex,hzero,hn,he]

/-- A core label on a valid coordinate must be an actual endpoint. -/
theorem chainVertex_core_cases (c : ChainIndex) (j : Nat) (v : Vertex)
    (hj : j≤chainLen c) (h : chainVertex c j=Sum.inl v) :
    (j=0 ∧ (chainSpec c).first=v) ∨
    (j=chainLen c ∧ (chainSpec c).last=some v) := by
  by_cases h0 : j=0
  · subst j
    exact Or.inl ⟨rfl,by simpa [chainVertex] using h⟩
  · by_cases hk : j-1<interiorCount c
    · simp [chainVertex,h0,hk] at h
    · by_cases hc : c.val<26
      · have hcount := chain_core_interior c hc
        have hj' : j=chainLen c := by omega
        have hs := chain_core_spec c hc
        have hv : (coreRow ⟨c.val,hc⟩).right=v := by
          simpa [chainVertex,h0,hk,hs] using h
        exact Or.inr ⟨hj',by rw [hs]; simp [hv]⟩
      · have hcount := chain_arm_interior c hc
        omega

theorem chainVertex_interior_cases (c : ChainIndex) (j : Nat) (v : Fin 174)
    (h : chainVertex c j=Sum.inr v) :
    ∃ k : Nat, ∃ hk : k<interiorCount c,
      j=k+1 ∧ interiorID c k hk=v := by
  by_cases h0 : j=0
  · simp [chainVertex,h0] at h
  · by_cases hk : j-1<interiorCount c
    · exact ⟨j-1,hk,by omega,by simpa [chainVertex,h0,hk] using h⟩
    · simp [chainVertex,h0,hk] at h

/-- Every interior vertex on any chain determines its unique chain and
    coordinate, regardless of the orientation of an edge incident to it. -/
theorem chainVertex_interior_unique (c d : ChainIndex) (j k : Nat)
    (hk : k<interiorCount d)
    (h : chainVertex c j=Sum.inr (interiorID d k hk)) :
    c=d ∧ j=k+1 := by
  obtain ⟨l,hl,hj,he⟩ := chainVertex_interior_cases c j _ h
  have hu := interiorID_unique c d l k hl hk he
  have hkl := hu.2
  exact ⟨hu.1,by omega⟩

/-- Different valid coordinates of a fixed chain are distinct actual vertices. -/
theorem chainVertex_injective (c : ChainIndex) (j k : Nat)
    (hj : j≤chainLen c) (hk : k≤chainLen c)
    (h : chainVertex c j=chainVertex c k) : j=k := by
  cases hv : chainVertex c j with
  | inl v =>
    have hv' : chainVertex c k=Sum.inl v := by simpa [hv] using h.symm
    rcases chainVertex_core_cases c j v hj hv with ⟨hj0,hjv⟩|⟨hj1,hjv⟩
    · rcases chainVertex_core_cases c k v hk hv' with ⟨hk0,hkv⟩|⟨hk1,hkv⟩
      · omega
      · exact False.elim ((chain_end_ne c v hkv) hjv)
    · rcases chainVertex_core_cases c k v hk hv' with ⟨hk0,hkv⟩|⟨hk1,hkv⟩
      · exact False.elim ((chain_end_ne c v hjv) hkv)
      · omega
  | inr v =>
    have hv' : chainVertex c k=Sum.inr v := by simpa [hv] using h.symm
    obtain ⟨a,ha,hja,hea⟩ := chainVertex_interior_cases c j v hv
    obtain ⟨b,hb,hkb,heb⟩ := chainVertex_interior_cases c k v hv'
    have hu := (interiorID_unique c c a b ha hb (hea.trans heb.symm)).2
    omega

end OPL181
