import LovaszCompressedSwitch

namespace LovaszMin.ReducedIntervalMate
open Classical
noncomputable section

/-- Convert the explicit Nat interval pairing into a genuine total
Fin involution with exactly the original omitted point fixed. -/
def finReplacement {m:Nat} (s:Fin (2*m+1)) (f:Nat→Nat) (Allowed:Nat→Nat→Prop)
    (h:ConsecutivePair.Valid m s.val f Allowed) (x:Fin (2*m+1)) : Fin (2*m+1) :=
  if hx:x=s then s else ⟨f x.val,by
    have hh:=h x.val (by omega) (fun he=>hx (Fin.ext he))
    omega⟩

theorem finReplacement_val {m:Nat} (s:Fin (2*m+1)) (f:Nat→Nat) (Allowed:Nat→Nat→Prop)
    (h:ConsecutivePair.Valid m s.val f Allowed) (x:Fin (2*m+1)) (hx:x≠s) :
    (finReplacement s f Allowed h x).val=f x.val := by
  simp [finReplacement,hx]

theorem finReplacement_spec {m:Nat} (s:Fin (2*m+1)) (f:Nat→Nat) (Allowed:Nat→Nat→Prop)
    (h:ConsecutivePair.Valid m s.val f Allowed)
    (hloop:∀ x,¬Allowed x x) :
    let F:=finReplacement s f Allowed h
    Function.Involutive F ∧ (∀ x,F x=x↔x=s) ∧
      ∀ x≠s,F x≠s ∧ Allowed x.val (F x).val := by
  let F:=finReplacement s f Allowed h
  have hfix : F s=s := by simp [F,finReplacement]
  have hrest (x:Fin (2*m+1)) (hx:x≠s) : F x≠s∧Allowed x.val (F x).val := by
    obtain ⟨_,hne,_,ha⟩:=h x.val (by omega) (fun he=>hx (Fin.ext he))
    have hv:=finReplacement_val s f Allowed h x hx
    exact ⟨fun he=>hne (hv.symm.trans (congrArg Fin.val he)),hv.symm ▸ ha⟩
  refine ⟨?_,?_,hrest⟩
  · intro x
    by_cases hx:x=s
    · subst x
      change F (F s)=s
      rw [hfix,hfix]
    · apply Fin.ext
      rw [finReplacement_val s f Allowed h (F x) (hrest x hx).1,
          finReplacement_val s f Allowed h x hx]
      exact (h x.val (by omega) (fun he=>hx (Fin.ext he))).2.2.1
  · intro x
    constructor
    · intro he
      by_contra hx
      have hh:=(hrest x hx).2
      change F x=x at he
      rw [he] at hh
      exact hloop _ hh
    · rintro rfl; exact hfix

theorem path_edge_irrefl (x:Nat) : ¬ConsecutivePair.PathEdge x x := by
  unfold ConsecutivePair.PathEdge
  omega

theorem one_chord_irrefl {a b:Nat} (hne:a≠b) (x:Nat) : ¬ConsecutivePair.OneChord a b x x := by
  unfold ConsecutivePair.OneChord
  rintro (h|⟨ha,hb⟩|⟨hb,ha⟩)
  · exact path_edge_irrefl _ h
  · exact hne (ha.symm.trans hb)
  · exact hne (ha.symm.trans hb)

theorem valid_path_fin {m:Nat} {s:Fin (2*m+1)} {f:Nat→Nat}
    (h:ConsecutivePair.Valid m s.val f ConsecutivePair.PathEdge) :
    ∃ F:Fin (2*m+1)→Fin (2*m+1),Function.Involutive F ∧
      (∀ x,F x=x↔x=s) ∧ ∀ x≠s,F x≠s ∧ pathStep x (F x) := by
  let F:=finReplacement s f _ h
  obtain ⟨hi,hfix,hrest⟩:=finReplacement_spec s f _ h path_edge_irrefl
  exact ⟨F,hi,hfix,fun x hx=>⟨(hrest x hx).1,(hrest x hx).2.elim
    (fun he=>Or.inl he.symm) (fun he=>Or.inr he.symm)⟩⟩

theorem valid_chord_fin {m:Nat} {s a b:Fin (2*m+1)} (hab:a.val<b.val)
    (has:a≠s) (hbs:b≠s)
    (h:ConsecutivePair.Valid m s.val (ConsecutivePair.chordMate a.val s.val b.val)
      (ConsecutivePair.OneChord a.val b.val)) :
    ∃ F:Fin (2*m+1)→Fin (2*m+1),Function.Involutive F ∧ (∀ x,F x=x↔x=s) ∧
      F a=b ∧ F b=a ∧ (∀ x≠s,F x≠s) ∧
      ∀ x,x≠s→x≠a→x≠b→pathStep x (F x) := by
  let F:=finReplacement s _ _ h
  obtain ⟨hi,hfix,hrest⟩:=finReplacement_spec s _ _ h (one_chord_irrefl (by omega : a.val≠b.val))
  have ha:F a=b := Fin.ext (by
    rw [finReplacement_val s _ _ h a has]
    simp [ConsecutivePair.chordMate])
  have hb:F b=a := Fin.ext (by
    rw [finReplacement_val s _ _ h b hbs]
    simp [ConsecutivePair.chordMate,show b.val≠a.val by omega])
  refine ⟨F,hi,hfix,ha,hb,fun x hx=>(hrest x hx).1,?_⟩
  intro x hx hxa hxb
  rcases (hrest x hx).2 with he|⟨he,_⟩|⟨he,_⟩
  · exact he.elim (fun he=>Or.inl he.symm) (fun he=>Or.inr he.symm)
  · exact False.elim (hxa (Fin.ext he))
  · exact False.elim (hxb (Fin.ext he))

#print axioms finReplacement_spec
#print axioms valid_path_fin
#print axioms valid_chord_fin
end
end LovaszMin.ReducedIntervalMate
