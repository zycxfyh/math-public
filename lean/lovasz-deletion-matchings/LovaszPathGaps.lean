import LovaszReducedSingleChord

namespace LovaszMin.PathGaps
open Classical
open ReducedIntervalMate
noncomputable section

/-- Disjoint even half-open intervals covering exactly the retained
indices. The interval pairing is a total involution fixing precisely
the explicitly omitted indices. -/
structure GapPlan (n : Nat) (removed : Fin n→Prop) where
  segments : List (Nat×Nat)
  cover : ∀ x:Fin n, ¬removed x ↔ ∃ a:Nat×Nat, a∈segments ∧ a.1≤x.val ∧ x.val<a.2
  even : ∀ a∈segments, a.2≤n ∧ (a.2-a.1)%2=0
  unique : ∀ (x : Fin n) (a b : Nat×Nat),
    a∈segments → b∈segments → a.1≤x.val → x.val<a.2 → b.1≤x.val → x.val<b.2 → a=b

theorem pair_gaps {n : Nat} {removed : Fin n→Prop} (A : GapPlan n removed) :
    ∃ f : Fin n→Fin n, Function.Involutive f ∧ (∀ x,f x=x ↔ removed x) ∧
      ∀ x,¬removed x→¬removed (f x) ∧ pathStep x (f x) := by
  let gap (x:Fin n) (h:¬removed x) := Classical.choose ((A.cover x).mp h)
  have hg (x:Fin n) (h:¬removed x) :
      gap x h∈A.segments ∧ (gap x h).1≤x.val ∧ x.val<(gap x h).2 :=
    Classical.choose_spec ((A.cover x).mp h)
  have hspec (x:Fin n) (h:¬removed x) :
      (gap x h).1≤ConsecutivePair.mate (gap x h).1 x.val ∧
      ConsecutivePair.mate (gap x h).1 x.val<(gap x h).2 ∧
      ConsecutivePair.mate (gap x h).1 (ConsecutivePair.mate (gap x h).1 x.val)=x.val ∧
      (ConsecutivePair.mate (gap x h).1 x.val=x.val+1 ∨
       x.val=ConsecutivePair.mate (gap x h).1 x.val+1) :=
    ConsecutivePair.mate_spec (hg x h).2.1 (hg x h).2.2 (A.even _ (hg x h).1).2
  let f (x:Fin n) : Fin n :=
    if h:¬removed x then ⟨ConsecutivePair.mate (gap x h).1 x.val,
      (hspec x h).2.1.trans_le (A.even _ (hg x h).1).1⟩ else x
  have hval (x:Fin n) (h:¬removed x) : (f x).val=ConsecutivePair.mate (gap x h).1 x.val := by
    simp [f,h]
  have hout (x:Fin n) (h:¬removed x) : ¬removed (f x) := (A.cover _).mpr
    ⟨gap x h,(hg x h).1,by rw [hval x h]; exact (hspec x h).1,
      by rw [hval x h]; exact (hspec x h).2.1⟩
  have hsame (x:Fin n) (h:¬removed x) : gap (f x) (hout x h)=gap x h := by
    apply A.unique (f x)
    · exact (hg (f x) (hout x h)).1
    · exact (hg _ h).1
    · exact (hg (f x) (hout x h)).2.1
    · exact (hg (f x) (hout x h)).2.2
    · rw [hval x h]; exact (hspec x h).1
    · rw [hval x h]; exact (hspec x h).2.1
  have hinv : Function.Involutive f := by
    intro x
    by_cases h:¬removed x
    · apply Fin.ext
      rw [hval _ (hout x h),hsame x h,hval x h]
      exact (hspec x h).2.2.1
    · have he : f x=x := by simp [f,h]
      rw [he,he]
  have hstep (x:Fin n) (h:¬removed x) : pathStep x (f x) := by
    unfold pathStep
    rw [hval x h]
    exact (hspec x h).2.2.2.elim (fun he=>Or.inl he.symm) (fun he=>Or.inr he.symm)
  refine ⟨f,hinv,?_,fun x hx=>⟨hout x hx,hstep x hx⟩⟩
  intro x
  by_cases h:removed x
  · simp [f,h]
  · refine ⟨?_,fun hh=>False.elim (h hh)⟩
    intro he
    have hh:=hstep x h
    rw [he] at hh
    unfold pathStep at hh
    omega

/-- After removing either the first or last index, and two ordered
holes of alternating parity, pair every remaining vertex along the
path. This is the explicit alternative endpoint matching blueprint. -/
theorem two_holes {m : Nat} (a b : Fin (2*m+1)) (hab:a.val<b.val)
    (hpar:parity a≠parity b) :
    ∃ d : Fin (2*m+1), (d.val=0∨d.val=2*m) ∧ d≠a ∧ d≠b ∧
      ∃ f : Fin (2*m+1)→Fin (2*m+1),Function.Involutive f ∧
      (∀ x,f x=x ↔ x=d∨x=a∨x=b) ∧
      ∀ x, x≠d→x≠a→x≠b→(f x≠d∧f x≠a∧f x≠b)∧pathStep x (f x) := by
  let d : Fin (2*m+1) := if parity a=0 then ⟨2*m,by omega⟩ else ⟨0,by omega⟩
  let lo : Nat := if parity a=0 then 0 else 1
  let hi : Nat := if parity a=0 then 2*m else 2*m+1
  have hlo:lo≤a.val := by unfold lo parity; split <;> omega
  have hhi:b.val<hi := by unfold hi parity at *; split <;> omega
  have hda:d≠a := by
    unfold d
    split <;> intro he <;> have h:=congrArg Fin.val he <;> simp at h <;> unfold parity at * <;> omega
  have hdb:d≠b := by
    unfold d
    split <;> intro he <;> have h:=congrArg Fin.val he <;> simp at h <;> unfold parity at * <;> omega
  have hd : d.val=0∨d.val=2*m := by unfold d; split <;> simp
  have hband (x:Fin (2*m+1)) : x≠d ↔ lo≤x.val ∧ x.val<hi := by
    unfold lo hi d
    by_cases h:parity a=0
    · simp only [h,if_true]; rw [ne_eq,Fin.ext_iff]; change x.val≠2*m ↔ 0≤x.val ∧ x.val<2*m; omega
    · simp only [h,if_false]; rw [ne_eq,Fin.ext_iff]; change x.val≠0 ↔ 1≤x.val ∧ x.val<2*m+1; omega
  let seg : List (Nat×Nat) := [(lo,a.val),(a.val+1,b.val),(b.val+1,hi)]
  let removed (x:Fin (2*m+1)) := x=d∨x=a∨x=b
  have hcover (x:Fin (2*m+1)) : ¬removed x ↔ ∃ z:Nat×Nat,z∈seg ∧ z.1≤x.val ∧ x.val<z.2 := by
    change ¬(x=d∨x=a∨x=b) ↔ _
    rw [not_or,not_or]
    change (x≠d ∧ x≠a ∧ x≠b) ↔ _
    rw [hband x]
    simp only [seg,List.mem_cons,List.not_mem_nil,or_false]
    constructor
    · rintro ⟨⟨hl,hh⟩,hna,hnb⟩
      have hna' : x.val≠a.val := fun h=>hna (Fin.ext h)
      have hnb' : x.val≠b.val := fun h=>hnb (Fin.ext h)
      by_cases hx:x.val<a.val
      · exact ⟨_,Or.inl rfl,hl,hx⟩
      by_cases hy:x.val<b.val
      · exact ⟨_,Or.inr (Or.inl rfl),by omega,hy⟩
      · exact ⟨_,Or.inr (Or.inr rfl),by omega,hh⟩
    · rintro ⟨z, hz, hl, hh⟩
      rcases hz with rfl|rfl|rfl <;> refine ⟨⟨by omega,by omega⟩,fun h=>?_,fun h=>?_⟩ <;>
        have hv:=congrArg Fin.val h <;> omega
  have hseg (z:Nat×Nat) (hz:z∈seg) : z.2≤2*m+1 ∧ (z.2-z.1)%2=0 := by
    simp only [seg,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl <;> constructor
    · omega
    · unfold lo parity; split <;> omega
    · omega
    · unfold parity at hpar; omega
    · unfold hi; split <;> omega
    · unfold hi; unfold parity at *; split <;> omega
  have huniq (x:Fin (2*m+1)) (z z':Nat×Nat) (hz:z∈seg) (hz':z'∈seg)
      (hl:z.1≤x.val) (hh:x.val<z.2) (hl':z'.1≤x.val) (hh':x.val<z'.2) : z=z' := by
    simp only [seg,List.mem_cons,List.not_mem_nil,or_false] at hz hz'
    rcases hz with rfl|rfl|rfl <;> rcases hz' with rfl|rfl|rfl <;> first | rfl | omega
  obtain ⟨f,hf,hfix,hstep⟩:=pair_gaps (show GapPlan (2*m+1) removed from ⟨seg,hcover,hseg,huniq⟩)
  exact ⟨d,hd,hda,hdb,f,hf,hfix,fun x hd ha hb=>by
    obtain ⟨hr,hs⟩:=hstep x (fun he=>he.elim hd (fun he=>he.elim ha hb))
    exact ⟨⟨fun h=>hr (Or.inl h),fun h=>hr (Or.inr (Or.inl h)),fun h=>hr (Or.inr (Or.inr h))⟩,hs⟩⟩

#print axioms pair_gaps
#print axioms two_holes
end
end LovaszMin.PathGaps
