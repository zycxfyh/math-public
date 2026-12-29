import LovaszPathGaps

namespace LovaszMin.PathGaps
open Classical ReducedIntervalMate
noncomputable section

/-- When two actual opposite-parity chords interlace, remove their
four endpoints and one old endpoint. The five remaining intervals
each have even length, so all can be paired consecutively. -/
theorem four_holes {m : Nat} (a b c d : Fin (2*m+1))
    (hab:a.val<b.val) (hbc:b.val<c.val) (hcd:c.val<d.val)
    (hac:parity a=parity c) (hbd:parity b=parity d)
    (hpar:parity a≠parity b) :
    ∃ r : Fin (2*m+1), (r.val=0∨r.val=2*m) ∧ r≠a ∧ r≠b ∧ r≠c ∧ r≠d ∧
      ∃ f : Fin (2*m+1)→Fin (2*m+1),Function.Involutive f ∧
      (∀ x,f x=x ↔ x=r∨x=a∨x=b∨x=c∨x=d) ∧
      ∀ x, x≠r→x≠a→x≠b→x≠c→x≠d→
        (f x≠r∧f x≠a∧f x≠b∧f x≠c∧f x≠d)∧pathStep x (f x) := by
  let r : Fin (2*m+1) := if parity a=0 then ⟨2*m,by omega⟩ else ⟨0,by omega⟩
  let lo : Nat := if parity a=0 then 0 else 1
  let hi : Nat := if parity a=0 then 2*m else 2*m+1
  have hlo:lo≤a.val := by unfold lo parity; split <;> omega
  have hhi:d.val<hi := by unfold hi parity at *; split <;> omega
  have hr : r.val=0∨r.val=2*m := by unfold r; split <;> simp
  have hband (x:Fin (2*m+1)) : x≠r ↔ lo≤x.val ∧ x.val<hi := by
    unfold lo hi r
    by_cases h:parity a=0
    · simp only [h,if_true]; rw [ne_eq,Fin.ext_iff]; change x.val≠2*m ↔ 0≤x.val ∧ x.val<2*m; omega
    · simp only [h,if_false]; rw [ne_eq,Fin.ext_iff]; change x.val≠0 ↔ 1≤x.val ∧ x.val<2*m+1; omega
  have hra:r≠a := Ne.symm ((hband a).mpr ⟨hlo,by omega⟩)
  have hrb:r≠b := Ne.symm ((hband b).mpr ⟨by omega,by omega⟩)
  have hrc:r≠c := Ne.symm ((hband c).mpr ⟨by omega,by omega⟩)
  have hrd:r≠d := Ne.symm ((hband d).mpr ⟨by omega,hhi⟩)
  let seg : List (Nat×Nat) := [(lo,a.val),(a.val+1,b.val),(b.val+1,c.val),(c.val+1,d.val),(d.val+1,hi)]
  let removed (x:Fin (2*m+1)) := x=r∨x=a∨x=b∨x=c∨x=d
  have hcover (x:Fin (2*m+1)) : ¬removed x ↔ ∃ z:Nat×Nat,z∈seg ∧ z.1≤x.val ∧ x.val<z.2 := by
    change ¬(x=r∨x=a∨x=b∨x=c∨x=d) ↔ _
    simp only [not_or]
    change (x≠r∧x≠a∧x≠b∧x≠c∧x≠d)↔_
    rw [hband x]
    simp only [seg,List.mem_cons,List.not_mem_nil,or_false]
    constructor
    · rintro ⟨⟨hl,hh⟩,hna,hnb,hnc,hnd⟩
      have hna' : x.val≠a.val := fun h=>hna (Fin.ext h)
      have hnb' : x.val≠b.val := fun h=>hnb (Fin.ext h)
      have hnc' : x.val≠c.val := fun h=>hnc (Fin.ext h)
      have hnd' : x.val≠d.val := fun h=>hnd (Fin.ext h)
      by_cases hx:x.val<a.val
      · exact ⟨_,Or.inl rfl,hl,hx⟩
      by_cases hy:x.val<b.val
      · exact ⟨_,Or.inr (Or.inl rfl),by omega,hy⟩
      by_cases hz:x.val<c.val
      · exact ⟨_,Or.inr (Or.inr (Or.inl rfl)),by omega,hz⟩
      by_cases ht:x.val<d.val
      · exact ⟨_,Or.inr (Or.inr (Or.inr (Or.inl rfl))),by omega,ht⟩
      · exact ⟨_,Or.inr (Or.inr (Or.inr (Or.inr rfl))),by omega,hh⟩
    · rintro ⟨z,hz,hl,hh⟩
      rcases hz with rfl|rfl|rfl|rfl|rfl <;>
        refine ⟨⟨by omega,by omega⟩,fun h=>?_,fun h=>?_,fun h=>?_,fun h=>?_⟩ <;>
        have hv:=congrArg Fin.val h <;> omega
  have hseg (z:Nat×Nat) (hz:z∈seg) : z.2≤2*m+1 ∧ (z.2-z.1)%2=0 := by
    simp only [seg,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl <;> constructor
    · omega
    · unfold lo parity; split <;> omega
    · omega
    · unfold parity at hpar; omega
    · omega
    · unfold parity at hac hpar; omega
    · omega
    · unfold parity at hac hbd hpar; omega
    · unfold hi; split <;> omega
    · unfold hi; unfold parity at *; split <;> omega
  have huniq (x:Fin (2*m+1)) (z z':Nat×Nat) (hz:z∈seg) (hz':z'∈seg)
      (hl:z.1≤x.val) (hh:x.val<z.2) (hl':z'.1≤x.val) (hh':x.val<z'.2) : z=z' := by
    simp only [seg,List.mem_cons,List.not_mem_nil,or_false] at hz hz'
    rcases hz with rfl|rfl|rfl|rfl|rfl <;> rcases hz' with rfl|rfl|rfl|rfl|rfl <;> first | rfl | omega
  obtain ⟨f,hf,hfix,hstep⟩:=pair_gaps (show GapPlan (2*m+1) removed from ⟨seg,hcover,hseg,huniq⟩)
  exact ⟨r,hr,hra,hrb,hrc,hrd,f,hf,hfix,fun x hr ha hb hc hd=>by
    obtain ⟨hn,hs⟩:=hstep x (fun he=>he.elim hr (fun he=>he.elim ha (fun he=>he.elim hb (fun he=>he.elim hc hd))))
    exact ⟨⟨fun h=>hn (Or.inl h),fun h=>hn (Or.inr (Or.inl h)),fun h=>hn (Or.inr (Or.inr (Or.inl h))),
      fun h=>hn (Or.inr (Or.inr (Or.inr (Or.inl h)))),fun h=>hn (Or.inr (Or.inr (Or.inr (Or.inr h))))⟩,hs⟩⟩

#print axioms four_holes
end
end LovaszMin.PathGaps
