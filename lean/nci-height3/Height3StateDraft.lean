/- UNCOMPILED M4 draft. Actual principal downset legality; no stand-in
   arithmetic state machine. Requires the qualified Poset/Bottom and Exchange
   modules; no claim of acceptance until whole-module compilation. -/
import Height3CanonicalDraft
import Height3Exchange
set_option autoImplicit false

namespace NCIHeight3.Poset
open NCIHeight3.Exchange
variable {α : Type} [DecidableEq α]

def coatomList (P : FiniteBoundedPoset α) : List α := P.elems.filter (coatomB P)
def sharedList (P : FiniteBoundedPoset α) : List α := P.elems.filter (sharedB P)

theorem memCoatomList (P : FiniteBoundedPoset α) (x : α) :
    x ∈ coatomList P ↔ Coatom P x := by
  simp [coatomList, List.mem_filter, P.complete, coatomBIff]

theorem memSharedList (P : FiniteBoundedPoset α) (x : α) :
    x ∈ sharedList P ↔ sharedB P x = true := by
  simp [sharedList, List.mem_filter, P.complete]

theorem coatomListNodup (P : FiniteBoundedPoset α) : (coatomList P).Nodup := by
  exact P.nodup.filter (coatomB P)

theorem sharedListNodup (P : FiniteBoundedPoset α) : (sharedList P).Nodup := by
  exact P.nodup.filter (sharedB P)

theorem boolFalse {b : Bool} (h : b ≠ true) : b = false := by
  cases b <;> simp_all

theorem anyWitness (xs : List α) (p : α → Bool) :
    xs.any p = true ↔ ∃ x ∈ xs, p x = true := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    cases hp : p a
    · constructor
      · intro h
        have ht : xs.any p = true := by simpa [List.any, hp] using h
        obtain ⟨x, hx, hpx⟩ := ih.mp ht
        exact ⟨x, List.mem_cons_of_mem a hx, hpx⟩
      · intro h
        obtain ⟨x, hx, hpx⟩ := h
        rcases List.mem_cons.mp hx with he | he
        · subst x
          simp [hp] at hpx
        · have ht := ih.mpr ⟨x, he, hpx⟩
          simp [List.any, hp, ht]
    · constructor
      · intro _
        exact ⟨a, by simp, hp⟩
      · intro _
        simp [List.any, hp]

theorem countBound (xs : List α) (p : α → Bool) : xs.countP p ≤ xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases hp : p x <;> simp [List.countP_cons, hp] <;> omega

theorem countLength (xs : List α) (p : α → Bool) : xs.countP p = (xs.filter p).length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases hp : p x <;> simp [List.countP_cons, hp, ih]

theorem countFull (xs : List α) (p : α → Bool) (h : xs.countP p = xs.length) :
    ∀ x ∈ xs, p x = true := by
  exact List.countP_eq_length.mp h

theorem countTwo (xs : List α) (p : α → Bool) {a b : α}
    (ha : a ∈ xs) (hb : b ∈ xs) (hne : a ≠ b)
    (hpa : p a = true) (hpb : p b = true) : 2 ≤ xs.countP p := by
  induction xs with
  | nil => cases ha
  | cons x xs ih =>
    by_cases hxa : x = a
    · subst x
      have hbt : b ∈ xs := (List.mem_cons.mp hb).resolve_left (Ne.symm hne)
      have hp : 0 < xs.countP p := List.countP_pos_iff.mpr ⟨b, hbt, hpb⟩
      rw [List.countP_cons_of_pos hpa]
      omega
    · by_cases hxb : x = b
      · subst x
        have hat : a ∈ xs := (List.mem_cons.mp ha).resolve_left hne
        have hp : 0 < xs.countP p := List.countP_pos_iff.mpr ⟨a, hat, hpa⟩
        rw [List.countP_cons_of_pos hpb]
        omega
      · have hat : a ∈ xs := (List.mem_cons.mp ha).resolve_left (Ne.symm hxa)
        have hbt : b ∈ xs := (List.mem_cons.mp hb).resolve_left (Ne.symm hxb)
        have hp := ih hat hbt
        rw [List.countP_cons]
        split <;> omega

def Ordinary (P : FiniteBoundedPoset α) (x : α) : Prop :=
  x ≠ P.bot ∧ x ≠ P.top ∧ sharedB P x = false

theorem ordinaryDownsetsDisjoint (P : FiniteBoundedPoset α)
    {c d x : α} (hc : Coatom P c) (hd : Coatom P d) (hne : c ≠ d)
    (hx : Ordinary P x) : ¬ (Le P x c ∧ Le P x d) := by
  intro h
  by_cases hxc : Coatom P x
  · have h1 := coatomLeCoatom P hxc hc h.1
    have h2 := coatomLeCoatom P hxc hd h.2
    exact hne (h1.symm.trans h2)
  · have ha : InteriorAtom P x := ⟨hx.1, hx.2.1, hxc⟩
    have hne1 : x ≠ c := by intro he; subst c; exact hxc hc
    have hne2 : x ≠ d := by intro he; subst d; exact hxc hd
    have h1 := (aboveBIff P x c).mpr ⟨h.1, hne1⟩
    have h2 := (aboveBIff P x d).mpr ⟨h.2, hne2⟩
    have hdegree : 2 ≤ degree P x := by
      apply countTwo P.elems (fun y => aboveB P x y && !(decide (y = P.top)))
        (P.complete c) (P.complete d) hne
      · simp [h1, hc.1]
      · simp [h2, hd.1]
    have hshared := (sharedBIff P x).mpr ⟨ha, hdegree⟩
    rw [hx.2.2] at hshared
    contradiction

def rep (P : FiniteBoundedPoset α) (sel : List α) (b : Bool) (o : α → Bool)
    (x : α) : Bool :=
  if x = P.top then false else if x = P.bot then b else
    if sharedB P x then o x else sel.any (fun c => P.leB x c)

def AllCoatoms (P : FiniteBoundedPoset α) (sel : List α) : Prop :=
  ∀ c ∈ sel, Coatom P c

def State (P : FiniteBoundedPoset α) (mu : α → Int) (sel : List α)
    (b : Bool) (o : α → Bool) : Prop :=
  Nonempty (LegalTree P mu (rep P sel b o))

theorem repCongr (P : FiniteBoundedPoset α) (sel : List α) (b : Bool)
    (o o' : α → Bool) (h : ∀ a ∈ sharedList P, o a = o' a) :
    rep P sel b o = rep P sel b o' := by
  funext x
  cases hs : sharedB P x
  · simp [rep, hs]
  · have he := h x ((memSharedList P x).mpr hs)
    simp [rep, hs, he]

theorem repEmpty (P : FiniteBoundedPoset α) (mu : α → Int) :
    State P mu [] false (fun _ => false) := by
  have he : rep P [] false (fun _ => false) = fun _ => false := by
    funext x
    simp [rep]
  unfold State
  rw [he]
  exact ⟨LegalTree.empty⟩

/-- Lift the actual indexed add/sub constructors; exact pointwise output, not
    an assumed abstract transition. -/
theorem addState (P : FiniteBoundedPoset α) (mu : α → Int)
    (sel sel' : List α) (b b' : Bool) (o o' : α → Bool) (v : α)
    (hv : LeafAllowed P mu v)
    (hg : ∀ x, P.leB x v = true → rep P sel b o x = false)
    (he : rep P sel' b' o' = fun x => rep P sel b o x || P.leB x v)
    (hs : State P mu sel b o) : State P mu sel' b' o' := by
  obtain ⟨t⟩ := hs
  unfold State
  rw [he]
  exact ⟨LegalTree.add t v hv hg⟩

theorem subState (P : FiniteBoundedPoset α) (mu : α → Int)
    (sel sel' : List α) (b b' : Bool) (o o' : α → Bool) (v : α)
    (hv : LeafAllowed P mu v)
    (hg : ∀ x, P.leB x v = true → rep P sel b o x = true)
    (he : rep P sel' b' o' = fun x => rep P sel b o x && !P.leB x v)
    (hs : State P mu sel b o) : State P mu sel' b' o' := by
  obtain ⟨t⟩ := hs
  unfold State
  rw [he]
  exact ⟨LegalTree.sub t v hv hg⟩

theorem coatomAdd (P : FiniteBoundedPoset α) (mu : α → Int) (hm : Mobius P mu)
    (hbt : P.bot ≠ P.top) {sel : List α} {o : α → Bool} {c : α}
    (hall : AllCoatoms P sel) (hc : Coatom P c) (hfresh : c ∉ sel)
    (hclear : ∀ a ∈ sharedList P, (o a && P.leB a c) = false)
    (hs : State P mu sel false o) :
    State P mu (c :: sel) true (fun a => o a || P.leB a c) := by
  apply addState P mu sel (c :: sel) false true o (fun a => o a || P.leB a c) c
  · exact ⟨hc.1, by rw [mobiusCoatom P mu hm hc]; decide⟩
  · intro x hle
    by_cases hxt : x = P.top
    · simp [rep, hxt]
    · by_cases hxb : x = P.bot
      · simp [rep, hxt, hxb]
      · cases hshared : sharedB P x
        · have hnone : sel.any (fun d => P.leB x d) = false := by
            apply boolFalse
            intro hany
            obtain ⟨d, hd, hxd⟩ := (anyWitness sel (fun d => P.leB x d)).mp hany
            have hne : c ≠ d := by intro he; subst d; exact hfresh hd
            exact ordinaryDownsetsDisjoint P hc (hall d hd) hne
              ⟨hxb, hxt, hshared⟩ ⟨hle, hxd⟩
          simp [rep, hxt, hxb, hshared, hnone]
        · have h := hclear x ((memSharedList P x).mpr hshared)
          simp [hle] at h
          simp [rep, hxt, hxb, hshared, h]
  · funext x
    by_cases hxt : x = P.top
    · subst x
      have hf := boolFalse (topNotBelowCoatom P hc)
      simp [rep, hf]
    · by_cases hxb : x = P.bot
      · subst x
        simp [rep, hbt, P.bot_le]
      · cases hshared : sharedB P x <;>
          simp [rep, hxt, hxb, hshared, List.any, Bool.or_comm]
  · exact hs

theorem sharedLeaf (P : FiniteBoundedPoset α) (height : HeightThree P)
    (mu : α → Int) (hm : Mobius P mu) {a : α} (ha : a ∈ sharedList P) :
    LeafAllowed P mu a ∧ Atom P a ∧ a ≠ P.top ∧ a ≠ P.bot := by
  have hs := (sharedBIff P a).mp ((memSharedList P a).mp ha)
  exact ⟨⟨hs.1.2.1, sharedNonCancelling P height mu hm hs.1 hs.2⟩,
    interiorAtomIsAtom P height hs.1, hs.1.2.1, hs.1.1⟩

theorem sharedLeafBool (P : FiniteBoundedPoset α) {a x : α} (ha : Atom P a) :
    P.leB x a = decide (x = P.bot ∨ x = a) := by
  by_cases hx : x = P.bot ∨ x = a
  · have hl := (principalAtom P ha).mpr hx
    simp [Le] at hl
    simp [hx, hl]
  · have hl : P.leB x a = false := boolFalse (fun he => hx ((principalAtom P ha).mp he))
    simp [hx, hl]

theorem sharedAdd (P : FiniteBoundedPoset α) (height : HeightThree P)
    (mu : α → Int) (hm : Mobius P mu) (hbt : P.bot ≠ P.top)
    {sel : List α} {o : α → Bool} {a : α} (ha : a ∈ sharedList P)
    (ho : o a = false) (hs : State P mu sel false o) :
    State P mu sel true (setAt o a true) := by
  have hleaf := sharedLeaf P height mu hm ha
  have hb := (memSharedList P a).mp ha
  apply addState P mu sel sel false true o (setAt o a true) a hleaf.1
  · intro x hx
    rcases (principalAtom P hleaf.2.1).mp hx with hx | hx
    · subst x
      simp [rep, hbt]
    · subst x
      simp [rep, hleaf.2.2.1, hleaf.2.2.2, hb, ho]
  · funext x
    rw [sharedLeafBool P hleaf.2.1]
    by_cases hxb : x = P.bot
    · subst x
      simp [rep, hbt]
    · by_cases hxa : x = a
      · subst x
        simp [rep, hleaf.2.2.1, hleaf.2.2.2, hb, ho, setAt]
      · simp [rep, hxb, hxa, setAt]
  · exact hs

theorem sharedSub (P : FiniteBoundedPoset α) (height : HeightThree P)
    (mu : α → Int) (hm : Mobius P mu) (hbt : P.bot ≠ P.top)
    {sel : List α} {o : α → Bool} {a : α} (ha : a ∈ sharedList P)
    (ho : o a = true) (hs : State P mu sel true o) :
    State P mu sel false (setAt o a false) := by
  have hleaf := sharedLeaf P height mu hm ha
  have hb := (memSharedList P a).mp ha
  apply subState P mu sel sel true false o (setAt o a false) a hleaf.1
  · intro x hx
    rcases (principalAtom P hleaf.2.1).mp hx with hx | hx
    · subst x
      simp [rep, hbt]
    · subst x
      simp [rep, hleaf.2.2.1, hleaf.2.2.2, hb, ho]
  · funext x
    rw [sharedLeafBool P hleaf.2.1]
    by_cases hxb : x = P.bot
    · subst x
      simp [rep, hbt]
    · by_cases hxa : x = a
      · subst x
        simp [rep, hleaf.2.2.1, hleaf.2.2.2, hb, ho, setAt]
      · simp [rep, hxb, hxa, setAt]
  · exact hs

theorem bottomLeafBool (P : FiniteBoundedPoset α) (x : α) :
    P.leB x P.bot = decide (x = P.bot) := by
  by_cases hx : x = P.bot
  · subst x
    simp [P.refl]
  · have hn := boolFalse (fun h => hx (P.antisymm x P.bot h (P.bot_le x)))
    simp [hx, hn]

theorem bottomAdd (P : FiniteBoundedPoset α) (mu : α → Int)
    (hbt : P.bot ≠ P.top) (hmu : mu P.bot ≠ 0)
    {sel : List α} {o : α → Bool} (hs : State P mu sel false o) :
    State P mu sel true o := by
  apply addState P mu sel sel false true o o P.bot ⟨hbt, hmu⟩
  · intro x hx
    have h := P.antisymm x P.bot hx (P.bot_le x)
    subst x
    simp [rep, hbt]
  · funext x
    rw [bottomLeafBool]
    by_cases h : x = P.bot
    · subst x; simp [rep, hbt]
    · simp [rep, h]
  · exact hs

theorem bottomSub (P : FiniteBoundedPoset α) (mu : α → Int)
    (hbt : P.bot ≠ P.top) (hmu : mu P.bot ≠ 0)
    {sel : List α} {o : α → Bool} (hs : State P mu sel true o) :
    State P mu sel false o := by
  apply subState P mu sel sel true false o o P.bot ⟨hbt, hmu⟩
  · intro x hx
    have h := P.antisymm x P.bot hx (P.bot_le x)
    subst x
    simp [rep, hbt]
  · funext x
    rw [bottomLeafBool]
    by_cases h : x = P.bot
    · subst x; simp [rep, hbt]
    · simp [rep, h]
  · exact hs

theorem liftClearTrace (P : FiniteBoundedPoset α) (height : HeightThree P)
    (mu : α → Int) (hm : Mobius P mu) (hbt : P.bot ≠ P.top)
    (sel : List α) (c : α) {n : Nat} {o final : α → Bool}
    (trace : ClearTrace (sharedList P) (fun a => P.leB a c) n o final) :
    State P mu sel false o → State P mu sel false final := by
  induction trace with
  | done _ => intro h; exact h
  | @step k o final a b ha hb hao hac hbo hbc hadd hsub rest ih =>
    intro hs
    have hne : a ≠ b := by intro h; subst b; simp_all
    have hsa : setAt o b true a = true := by simp [setAt, hne, hao]
    have h1 := sharedAdd P height mu hm hbt hb hbo hs
    have h2 := sharedSub P height mu hm hbt ha hsa h1
    exact ih h2

theorem finish (P : FiniteBoundedPoset α) (height : HeightThree P)
    (mu : α → Int) (hbt : P.bot ≠ P.top) {sel : List α} {o : α → Bool}
    (hsel : ∀ c ∈ coatomList P, c ∈ sel)
    (ho : (sharedList P).countP o = (sharedList P).length)
    (hs : State P mu sel true o) : Nonempty (LegalTree P mu (target P)) := by
  have he : rep P sel true o = target P := by
    funext x
    by_cases ht : x = P.top
    · simp [rep, target, ht]
    · by_cases hb : x = P.bot
      · simp [rep, target, ht, hb]
      · cases hshared : sharedB P x
        · obtain ⟨c, hc, hl⟩ := coatomAbove P height ht
          have hn := hsel c ((memCoatomList P c).mpr hc)
          have hany := (anyWitness sel (fun c => P.leB x c)).mpr ⟨c, hn, hl⟩
          simp [rep, target, ht, hb, hshared, hany]
        · have hfull := countFull (sharedList P) o ho x ((memSharedList P x).mpr hshared)
          simp [rep, target, ht, hb, hshared, hfull]
  rw [← he]
  exact hs

theorem uniqueCoatomWins (P : FiniteBoundedPoset α) (height : HeightThree P)
    (mu : α → Int) (hm : Mobius P mu) {c : α} (hc : Coatom P c)
    (uniq : ∀ d, Coatom P d → d = c) : Nonempty (LegalTree P mu (target P)) := by
  have he : (fun x => P.leB x c) = target P := by
    funext x
    by_cases ht : x = P.top
    · have hn := boolFalse (fun h => ((uniqueCoatomCovers P height hc uniq x).mp h) ht)
      rw [ht] at hn
      simp [target, ht, hn]
    · have hl := (uniqueCoatomCovers P height hc uniq x).mpr ht
      change P.leB x c = true at hl
      simp [target, ht, hl]
  rw [← he]
  exact allowedPrincipal P mu c ⟨hc.1, by rw [mobiusCoatom P mu hm hc]; decide⟩

#print axioms ordinaryDownsetsDisjoint
#print axioms repEmpty
#print axioms coatomAdd
#print axioms sharedAdd
#print axioms sharedSub
#print axioms bottomAdd
#print axioms bottomSub
#print axioms liftClearTrace
#print axioms finish
#print axioms uniqueCoatomWins
end NCIHeight3.Poset
