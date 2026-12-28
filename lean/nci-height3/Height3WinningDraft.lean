/- UNCOMPILED M5/M6 draft: entire constructive height-three winning tree.
   Depends on real original LegalTree guards, not bare cardinal equivalence.
   Whole-module kernel acceptance is still required. -/
import Height3StateDraft
import Height3IncidenceDraft
import Height3Schedule
import Height3MapLiftDraft
set_option autoImplicit false

namespace NCIHeight3.Poset
open NCIHeight3.Exchange NCIHeight3
variable {α : Type} [DecidableEq α]

theorem countFilter (xs : List α) (p q : α → Bool) :
    (xs.filter p).countP q = xs.countP (fun a => p a && q a) := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    cases hp : p a <;> cases hq : q a <;> simp [List.countP_cons, hp, hq, ih]

theorem countComplement (xs : List α) (p : α → Bool) :
    xs.countP p + xs.countP (fun a => !p a) = xs.length := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    cases hp : p a <;> simp [List.countP_cons, hp] <;> omega

theorem countDisjointUnion (xs : List α) (p q : α → Bool)
    (h : ∀ a ∈ xs, (p a && q a) = false) :
    xs.countP (fun a => p a || q a) = xs.countP p + xs.countP q := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have ha := h a (by simp)
    have ht : ∀ x ∈ xs, (p x && q x) = false := by
      intro x hx
      exact h x (by simp [hx])
    have hi := ih ht
    cases hp : p a <;> cases hq : q a <;>
      simp [List.countP_cons, hp, hq] at ha ⊢ <;> omega

theorem rMatches (P : FiniteBoundedPoset α) {c : α} (hc : Coatom P c) :
    rCoatom P c = (sharedList P).countP (fun a => P.leB a c) := by
  unfold rCoatom sharedList
  rw [countFilter]
  apply List.countP_congr
  intro a _
  cases hs : sharedB P a
  · simp [hs]
  · have ha := ((sharedBIff P a).mp hs).1
    have hne : a ≠ c := by intro h; subst c; exact ha.2.2 hc
    simp [hs, incidentB, aboveB, hne, hc.1]

def weight (P : FiniteBoundedPoset α) (c : α) : Int := (rCoatom P c : Int)-1
def cap (P : FiniteBoundedPoset α) : Int := ((sharedList P).length : Int)-1
def occ (P : FiniteBoundedPoset α) (o : α → Bool) : Nat := (sharedList P).countP o

theorem weightSum (P : FiniteBoundedPoset α) (xs : List α) :
    (xs.map (weight P)).sum =
      (xs.map (fun c => (rCoatom P c : Int))).sum - (xs.length : Int) := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, weight, Int.natCast_add] at *
    omega

theorem zeroBottomWeightSum (P : FiniteBoundedPoset α) (height : HeightThree P)
    (mu : α → Int) (hm : Mobius P mu) (hbt : P.bot ≠ P.top)
    (hbc : ¬ Coatom P P.bot) (hz : mu P.bot = 0) :
    ((coatomList P).map (weight P)).sum = cap P := by
  have hbottom := mobiusBottomByCoatom P height mu hm hbt hbc
  have hc := countLength P.elems (coatomB P)
  have hr := countLength P.elems (sharedB P)
  change mCoatoms P = (coatomList P).length at hc
  change nShared P = (sharedList P).length at hr
  have hw := weightSum P (coatomList P)
  change ((coatomList P).map (weight P)).sum =
    edgesByCoatom P - ((coatomList P).length : Int) at hw
  unfold cap
  omega

/-- The actual object partition remains a permutation; this derives a fresh
    head and never infers object identity from scalar weight. -/
theorem permFresh (P : FiniteBoundedPoset α) (sel rest : List α) (c : α)
    (hp : (coatomList P).Perm (sel ++ c :: rest)) :
    AllCoatoms P sel ∧ Coatom P c ∧ c ∉ sel ∧
      (coatomList P).Perm ((c :: sel) ++ rest) := by
  have hnext : (coatomList P).Perm (c :: (sel ++ rest)) :=
    hp.trans List.perm_middle
  have hnodup := hnext.nodup (coatomListNodup P)
  refine ⟨?_, ?_, ?_, hnext⟩
  · intro d hd
    apply (memCoatomList P d).mp
    exact hp.mem_iff.mpr (by simp [hd])
  · apply (memCoatomList P c).mp
    exact hnext.mem_iff.mpr (by simp)
  · intro hc
    exact (List.nodup_cons.mp hnodup).1 (by simp [hc])

theorem allSelected (P : FiniteBoundedPoset α) (sel : List α)
    (hp : (coatomList P).Perm sel) : ∀ c ∈ coatomList P, c ∈ sel := by
  intro c hc
  exact hp.mem_iff.mp hc

theorem coatomListNonempty (P : FiniteBoundedPoset α) (height : HeightThree P)
    (hbt : P.bot ≠ P.top) : coatomList P ≠ [] := by
  obtain ⟨c, hc, _⟩ := coatomAbove P height hbt
  have h := (memCoatomList P c).mpr hc
  intro he
  rw [he] at h
  simp at h

theorem uniqueFromListLength (P : FiniteBoundedPoset α) (height : HeightThree P)
    (mu : α → Int) (hm : Mobius P mu) (hlen : (coatomList P).length = 1) :
    Nonempty (LegalTree P mu (target P)) := by
  cases hC : coatomList P with
  | nil => simp [hC] at hlen
  | cons c rest =>
    cases rest with
    | nil =>
      have hc : Coatom P c := (memCoatomList P c).mp (by simp [hC])
      apply uniqueCoatomWins P height mu hm hc
      intro d hd
      have h := (memCoatomList P d).mpr hd
      simpa [hC] using h
    | cons d rest =>
      simp [hC] at hlen

/-- Drain shared occupancy under the nonzero-bottom-leaf branch. There may be
    extra bottom toggles relative to the optimized human construction. -/
theorem emptySharedByCount (P : FiniteBoundedPoset α) (height : HeightThree P)
    (mu : α → Int) (hm : Mobius P mu) (hbt : P.bot ≠ P.top)
    (hne : mu P.bot ≠ 0) (sel : List α) (n : Nat) :
    ∀ (b : Bool) (o : α → Bool), occ P o = n → State P mu sel b o →
      ∃ out : α → Bool, State P mu sel false out ∧ occ P out = 0 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro b o hn hs
    by_cases hz : n = 0
    · have h0 : occ P o = 0 := by omega
      cases b
      · exact ⟨o, hs, h0⟩
      · exact ⟨o, bottomSub P mu hbt hne hs, h0⟩
    · have hpos : 0 < (sharedList P).countP o := by
        change (sharedList P).countP o = n at hn
        omega
      obtain ⟨a, ha, hoa⟩ := List.countP_pos_iff.mp hpos
      have hon : State P mu sel true o := by
        cases b
        · exact bottomAdd P mu hbt hne hs
        · exact hs
      let o' := setAt o a false
      have hs' : State P mu sel false o' := sharedSub P height mu hm hbt ha hoa hon
      have hc := setAtCount (sharedList P) (sharedListNodup P) a ha o false
      simp [hoa] at hc
      change occ P o' + 1 = occ P o at hc
      have hlt : occ P o' < n := by omega
      exact ih _ hlt false o' rfl hs'

theorem fillSharedByDeficit (P : FiniteBoundedPoset α) (height : HeightThree P)
    (mu : α → Int) (hm : Mobius P mu) (hbt : P.bot ≠ P.top)
    (hne : mu P.bot ≠ 0) (sel : List α) (n : Nat) :
    ∀ o : α → Bool, (sharedList P).length - occ P o = n →
      State P mu sel false o →
      ∃ out : α → Bool, State P mu sel false out ∧ occ P out = (sharedList P).length := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro o hn hs
    have hbound := countBound (sharedList P) o
    change occ P o ≤ (sharedList P).length at hbound
    by_cases hz : n = 0
    · exact ⟨o, hs, by omega⟩
    · have hc := countComplement (sharedList P) o
      change occ P o + (sharedList P).countP (fun a => !o a) = (sharedList P).length at hc
      have hpos : 0 < (sharedList P).countP (fun a => !o a) := by omega
      obtain ⟨a, ha, hoa⟩ := List.countP_pos_iff.mp hpos
      have hfalse : o a = false := by cases h : o a <;> simp [h] at hoa ⊢
      let o' := setAt o a true
      have hs' : State P mu sel false o' :=
        bottomSub P mu hbt hne (sharedAdd P height mu hm hbt ha hfalse hs)
      have hd := setAtCount (sharedList P) (sharedListNodup P) a ha o true
      simp [hfalse] at hd
      change occ P o' = occ P o + 1 at hd
      have hlt : (sharedList P).length - occ P o' < n := by omega
      exact ih _ hlt o' rfl hs'

theorem selectAllWhenBottomAllowed (P : FiniteBoundedPoset α) (height : HeightThree P)
    (mu : α → Int) (hm : Mobius P mu) (hbt : P.bot ≠ P.top)
    (hne : mu P.bot ≠ 0) (rem : List α) :
    ∀ (sel : List α) (o : α → Bool),
      (coatomList P).Perm (sel ++ rem) → occ P o = 0 →
      State P mu sel false o →
      ∃ (sel' : List α) (out : α → Bool),
        (coatomList P).Perm sel' ∧ State P mu sel' false out ∧ occ P out = 0 := by
  induction rem with
  | nil =>
    intro sel o hp ho hs
    exact ⟨sel, o, by simpa using hp, hs, ho⟩
  | cons c rest ih =>
    intro sel o hp ho hs
    have hf := permFresh P sel rest c hp
    have hclear : ∀ a ∈ sharedList P, (o a && P.leB a c) = false := by
      intro a ha
      change (sharedList P).countP o = 0 at ho
      have h := List.countP_eq_zero.mp ho a ha
      have hfalse : o a = false := boolFalse h
      simp [hfalse]
    let o' : α → Bool := fun a => o a || P.leB a c
    have hs' : State P mu (c :: sel) true o' :=
      coatomAdd P mu hm hbt hf.1 hf.2.1 hf.2.2.1 hclear hs
    obtain ⟨out, hstate, hcount⟩ := emptySharedByCount P height mu hm hbt hne
      (c :: sel) (occ P o') true o' rfl hs'
    exact ih (c :: sel) out hf.2.2.2 hcount hstate

theorem winNonzeroBottom (P : FiniteBoundedPoset α) (height : HeightThree P)
    (mu : α → Int) (hm : Mobius P mu) (hbt : P.bot ≠ P.top)
    (hne : mu P.bot ≠ 0) : Nonempty (LegalTree P mu (target P)) := by
  have hz : occ P (fun _ => false) = 0 := by simp [occ]
  obtain ⟨sel, o, hp, hs, _⟩ := selectAllWhenBottomAllowed P height mu hm hbt hne
    (coatomList P) [] (fun _ => false) (by simp) hz (repEmpty P mu)
  obtain ⟨out, hout, hfull⟩ := fillSharedByDeficit P height mu hm hbt hne sel
    ((sharedList P).length - occ P o) o rfl hs
  exact finish P height mu hbt (allSelected P sel hp) hfull (bottomAdd P mu hbt hne hout)

/-- Zero-bottom branch: recurse on labelled remaining coatoms. The final
    addition is *not* followed by subtraction. -/
theorem winZeroFromRemaining (P : FiniteBoundedPoset α) (height : HeightThree P)
    (mu : α → Int) (hm : Mobius P mu) (hbt : P.bot ≠ P.top) (rem : List α) :
    ∀ (sel : List α) (o : α → Bool),
      (coatomList P).Perm (sel ++ rem) → rem ≠ [] →
      PrefixBounded (cap P) (occ P o : Int) (rem.map (weight P)) →
      (rem.map (weight P)).sum = cap P - (occ P o : Int) →
      State P mu sel false o → Nonempty (LegalTree P mu (target P)) := by
  induction rem with
  | nil =>
    intro sel o hp hne hpref hsum hs
    exact False.elim (hne rfl)
  | cons c rest ih =>
    intro sel o hp hne hpref hsum hs
    have hf := permFresh P sel rest c hp
    have hstep : 0 ≤ (occ P o : Int) + weight P c ∧
        (occ P o : Int) + weight P c ≤ cap P := by
      have h := hpref 1 (by simp)
      simpa [List.take_succ_cons] using h
    have hr := rMatches P hf.2.1
    have hcomp := countComplement (sharedList P) (fun a => P.leB a c)
    let R := sharedList P
    have hcapacity : R.countP o ≤ R.countP (fun a => !P.leB a c) := by
      change occ P o ≤ (sharedList P).countP (fun a => !P.leB a c)
      simp only [weight, cap] at hstep
      omega
    obtain ⟨o0, trace, hcount, hclear⟩ :=
      clearNeighbours R (sharedListNodup P) o (fun a => P.leB a c) hcapacity
    have hclear' : ∀ a ∈ sharedList P, (o0 a && P.leB a c) = false := by
      intro a ha
      exact boolFalse (hclear a ha)
    have hs0 := liftClearTrace P height mu hm hbt sel c trace hs
    let o1 : α → Bool := fun a => o0 a || P.leB a c
    have hs1 : State P mu (c :: sel) true o1 :=
      coatomAdd P mu hm hbt hf.1 hf.2.1 hf.2.2.1 hclear' hs0
    have hsumcount := countDisjointUnion R o0 (fun a => P.leB a c) hclear'
    change occ P o1 = occ P o0 + R.countP (fun a => P.leB a c) at hsumcount
    change occ P o0 = occ P o at hcount
    have hadded : occ P o1 = occ P o + rCoatom P c := by
      change occ P o1 = occ P o0 + (sharedList P).countP (fun a => P.leB a c) at hsumcount
      rw [hsumcount, hcount, ← hr]
    have hsum' : weight P c + (rest.map (weight P)).sum =
        cap P - (occ P o : Int) := by simpa using hsum
    by_cases hlast : rest = []
    · subst rest
      have hend : occ P o1 = (sharedList P).length := by
        simp [weight, cap] at hsum'
        omega
      have hperm : (coatomList P).Perm (c :: sel) := by simpa using hf.2.2.2
      exact finish P height mu hbt (allSelected P (c :: sel) hperm) hend hs1
    · have hpos : 0 < R.countP o1 := by
        change 0 < occ P o1
        simp only [weight, cap] at hstep
        omega
      obtain ⟨a, ha, hoa⟩ := List.countP_pos_iff.mp hpos
      let o2 := setAt o1 a false
      have hs2 : State P mu (c :: sel) false o2 :=
        sharedSub P height mu hm hbt ha hoa hs1
      have hd := setAtCount R (sharedListNodup P) a ha o1 false
      simp [hoa] at hd
      change occ P o2 + 1 = occ P o1 at hd
      have hq : (occ P o2 : Int) = (occ P o : Int) + weight P c := by
        unfold weight
        omega
      have hnext : PrefixBounded (cap P) (occ P o2 : Int) (rest.map (weight P)) := by
        intro k hk
        have hk' : k+1 ≤ ((c :: rest).map (weight P)).length := by
          simp only [List.map_cons, List.length_cons]
          omega
        have hh := hpref (k+1) hk'
        simp only [List.map_cons, List.take_succ_cons, List.sum_cons] at hh
        omega
      have hnextSum : (rest.map (weight P)).sum = cap P - (occ P o2 : Int) := by omega
      exact ih (c :: sel) o2 hf.2.2.2 hlast hnext hnextSum hs2

theorem winZeroBottom (P : FiniteBoundedPoset α) (height : HeightThree P)
    (mu : α → Int) (hm : Mobius P mu) (hbt : P.bot ≠ P.top)
    (hbc : ¬ Coatom P P.bot) (hz : mu P.bot = 0) :
    Nonempty (LegalTree P mu (target P)) := by
  have hsum := zeroBottomWeightSum P height mu hm hbt hbc hz
  by_cases hN : (sharedList P).length = 0
  · have hR : sharedList P = [] := by simpa using hN
    have hzero : sumMap (coatomList P) (fun c => (rCoatom P c : Int)) = 0 := by
      calc
        _ = sumMap (coatomList P) (fun _ => 0) := by
          apply sumMapCongr
          intro c hc
          have hr := rMatches P ((memCoatomList P c).mp hc)
          simp [hR] at hr
          simp [hr]
        _ = 0 := sumMapZero _
    have hweight := weightSum P (coatomList P)
    change ((coatomList P).map (weight P)).sum =
      sumMap (coatomList P) (fun c => (rCoatom P c : Int)) -
        ((coatomList P).length : Int) at hweight
    have hlen : (coatomList P).length = 1 := by
      simp [cap, hN] at hsum
      omega
    exact uniqueFromListLength P height mu hm hlen
  · have hcap : 0 ≤ cap P := by unfold cap; omega
    have hweights : ∀ t ∈ (coatomList P).map (weight P), -1 ≤ t ∧ t ≤ cap P := by
      intro t ht
      obtain ⟨c, hc, heq⟩ := List.mem_map.mp ht
      subst t
      have hr := rMatches P ((memCoatomList P c).mp hc)
      have hbound := countBound (sharedList P) (fun a => P.leB a c)
      unfold weight cap
      omega
    obtain ⟨weights, hw, hpref, hend⟩ :=
      greedySchedule (cap P) 0 ((coatomList P).map (weight P)) hcap (by omega)
        (by omega) hweights (by simpa using hsum)
    obtain ⟨order, ho, hmap⟩ := liftMapPerm (weight P) hw
    have hne : order ≠ [] := by
      intro h
      have hC := ho.length_eq
      simp [h] at hC
      exact coatomListNonempty P height hbt (by simpa using hC)
    have h0 : occ P (fun _ => false) = 0 := by simp [occ]
    apply winZeroFromRemaining P height mu hm hbt order [] (fun _ => false)
    · simpa using ho
    · exact hne
    · rw [hmap, h0]
      simpa using hpref
    · rw [hmap, h0]
      omega
    · exact repEmpty P mu

/-- Full original target theorem, relative to any solution of the original
    top-based Möbius recurrence, with actual legal left-linear tree witness. -/
theorem height3Winning (P : FiniteBoundedPoset α) (height : HeightThree P)
    (mu : α → Int) (hm : Mobius P mu) :
    Nonempty (LegalTree P mu (target P)) := by
  by_cases hbt : P.bot = P.top
  · have he : target P = fun _ => false := by
      funext x
      simp [target, botTopEqualAll P hbt x]
    rw [he]
    exact ⟨LegalTree.empty⟩
  · by_cases hbc : Coatom P P.bot
    · apply uniqueCoatomWins P height mu hm hbc
      intro c hc
      by_cases h : c = P.bot
      · exact h
      · exact False.elim (hc.1 (hbc.2 c (botLt P h)))
    · by_cases hz : mu P.bot = 0
      · exact winZeroBottom P height mu hm hbt hbc hz
      · exact winNonzeroBottom P height mu hm hbt hz

theorem height3Original (P : FiniteBoundedPoset α) (height : HeightThree P) :
    ∃ mu : α → Int, Mobius P mu ∧
      (∀ nu : α → Int, Mobius P nu → nu = mu) ∧
      Nonempty (LegalTree P mu (target P)) := by
  have hm := canonicalMu_spec P height
  exact ⟨canonicalMu P, hm, fun _ h => mobius_unique P height h,
    height3Winning P height (canonicalMu P) hm⟩

#print axioms permFresh
#print axioms emptySharedByCount
#print axioms fillSharedByDeficit
#print axioms selectAllWhenBottomAllowed
#print axioms winNonzeroBottom
#print axioms winZeroFromRemaining
#print axioms winZeroBottom
#print axioms height3Winning
#print axioms height3Original
end NCIHeight3.Poset
