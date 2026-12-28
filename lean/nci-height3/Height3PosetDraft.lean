/- STATIC DRAFT: next layer of NCI height-three formalisation.
   Not kernel-checked yet. Defines original finite-poset/da-tree semantics
   before using incidence compression. No Mathlib needed for this layer. -/
import Init
set_option autoImplicit false

namespace NCIHeight3.Poset

structure FiniteBoundedPoset (α : Type) where
  elems : List α
  nodup : elems.Nodup
  complete : ∀ x : α, x ∈ elems
  bot : α
  top : α
  leB : α → α → Bool
  refl : ∀ x, leB x x = true
  antisymm : ∀ x y, leB x y = true → leB y x = true → x = y
  trans : ∀ x y z, leB x y = true → leB y z = true → leB x z = true
  bot_le : ∀ x, leB bot x = true
  le_top : ∀ x, leB x top = true

variable {α : Type}

def Le (P : FiniteBoundedPoset α) (x y : α) : Prop := P.leB x y = true
def Lt (P : FiniteBoundedPoset α) (x y : α) : Prop := Le P x y ∧ x ≠ y

/-- Height is measured in strict edges, not number of vertices. -/
def HeightThree (P : FiniteBoundedPoset α) : Prop :=
  ∀ a b c d e, ¬ (Lt P a b ∧ Lt P b c ∧ Lt P c d ∧ Lt P d e)

def Coatom (P : FiniteBoundedPoset α) (x : α) : Prop :=
  x ≠ P.top ∧ ∀ y, Lt P x y → y = P.top

def Atom (P : FiniteBoundedPoset α) (x : α) : Prop :=
  x ≠ P.bot ∧ ∀ y, Lt P y x → y = P.bot

/-- Classify simultaneous atom-coatoms as coatoms, not as these atoms. -/
def InteriorAtom (P : FiniteBoundedPoset α) (x : α) : Prop :=
  x ≠ P.bot ∧ x ≠ P.top ∧ ¬ Coatom P x

theorem ltTrans (P : FiniteBoundedPoset α) {x y z : α}
    (hxy : Lt P x y) (hyz : Lt P y z) : Lt P x z := by
  refine ⟨P.trans x y z hxy.1 hyz.1, ?_⟩
  intro hxz
  subst z
  exact hxy.2 (P.antisymm x y hxy.1 hyz.1)

theorem botLt (P : FiniteBoundedPoset α) {x : α} (h : x ≠ P.bot) :
    Lt P P.bot x := ⟨P.bot_le x, Ne.symm h⟩

theorem ltTop (P : FiniteBoundedPoset α) {x : α} (h : x ≠ P.top) :
    Lt P x P.top := ⟨P.le_top x, h⟩

theorem botTopEqualAll (P : FiniteBoundedPoset α) (h : P.bot = P.top) (x : α) :
    x = P.top := by
  apply P.antisymm x P.top (P.le_top x)
  rw [← h]
  exact P.bot_le x

theorem aboveNonCoatom (P : FiniteBoundedPoset α) {x : α}
    (hxt : x ≠ P.top) (hn : ¬ Coatom P x) :
    ∃ y, Lt P x y ∧ y ≠ P.top := by
  classical
  by_cases hex : ∃ y, Lt P x y ∧ y ≠ P.top
  · exact hex
  · exfalso
    apply hn
    refine ⟨hxt, ?_⟩
    intro y hy
    by_cases hyt : y = P.top
    · exact hyt
    · exact False.elim (hex ⟨y, hy, hyt⟩)

theorem interiorAtomIsAtom (P : FiniteBoundedPoset α) (height : HeightThree P)
    {x : α} (hx : InteriorAtom P x) : Atom P x := by
  classical
  obtain ⟨y, hxy, hyt⟩ := aboveNonCoatom P hx.2.1 hx.2.2
  refine ⟨hx.1, ?_⟩
  intro z hzx
  by_cases hzb : z = P.bot
  · exact hzb
  · exact False.elim (height P.bot z x y P.top
      ⟨botLt P hzb, hzx, hxy, ltTop P hyt⟩)

theorem aboveInteriorAtomCoatom (P : FiniteBoundedPoset α) (height : HeightThree P)
    {x y : α} (hx : InteriorAtom P x) (hxy : Lt P x y) (hyt : y ≠ P.top) :
    Coatom P y := by
  classical
  by_cases hy : Coatom P y
  · exact hy
  · obtain ⟨z, hyz, hzt⟩ := aboveNonCoatom P hyt hy
    exact False.elim (height P.bot x y z P.top
      ⟨botLt P hx.1, hxy, hyz, ltTop P hzt⟩)

/-- A coatom is reached in at most three strict steps by the height bound. -/
theorem coatomAbove (P : FiniteBoundedPoset α) (height : HeightThree P)
    {x : α} (hxt : x ≠ P.top) :
    ∃ c, Coatom P c ∧ Le P x c := by
  classical
  by_cases hx : Coatom P x
  · exact ⟨x, hx, P.refl x⟩
  · obtain ⟨y, hxy, hyt⟩ := aboveNonCoatom P hxt hx
    by_cases hy : Coatom P y
    · exact ⟨y, hy, hxy.1⟩
    · obtain ⟨z, hyz, hzt⟩ := aboveNonCoatom P hyt hy
      by_cases hz : Coatom P z
      · exact ⟨z, hz, (ltTrans P hxy hyz).1⟩
      · obtain ⟨w, hzw, hwt⟩ := aboveNonCoatom P hzt hz
        exact False.elim (height x y z w P.top
          ⟨hxy, hyz, hzw, ltTop P hwt⟩)

theorem coatomLeCoatom (P : FiniteBoundedPoset α) {c d : α}
    (hc : Coatom P c) (hd : Coatom P d) (h : Le P c d) : c = d := by
  classical
  by_cases he : c = d
  · exact he
  · exact False.elim (hd.1 (hc.2 d ⟨h, he⟩))

theorem topNotBelowCoatom (P : FiniteBoundedPoset α) {c : α}
    (hc : Coatom P c) : ¬ Le P P.top c := by
  intro h
  exact hc.1 (P.antisymm c P.top (P.le_top c) h)

theorem principalAtom (P : FiniteBoundedPoset α) {a x : α}
    (ha : Atom P a) : Le P x a ↔ x = P.bot ∨ x = a := by
  classical
  constructor
  · intro h
    by_cases he : x = a
    · exact Or.inr he
    · exact Or.inl (ha.2 x ⟨h, he⟩)
  · intro h
    rcases h with h | h
    · subst x
      exact P.bot_le a
    · subst x
      exact P.refl a

theorem principalCoatom (P : FiniteBoundedPoset α) {c x : α}
    (hc : Coatom P c) :
    Le P x c ↔ x = P.bot ∨ x = c ∨ (InteriorAtom P x ∧ Le P x c) := by
  classical
  constructor
  · intro h
    by_cases hb : x = P.bot
    · exact Or.inl hb
    · by_cases he : x = c
      · exact Or.inr (Or.inl he)
      · have hxt : x ≠ P.top := by
          intro ht
          subst x
          exact topNotBelowCoatom P hc h
        have hnc : ¬ Coatom P x := by
          intro hx
          exact he (coatomLeCoatom P hx hc h)
        exact Or.inr (Or.inr ⟨⟨hb, hxt, hnc⟩, h⟩)
  · intro h
    rcases h with hb | he | hi
    · subst x
      exact P.bot_le c
    · subst x
      exact P.refl c
    · exact hi.2

theorem uniqueCoatomCovers (P : FiniteBoundedPoset α) (height : HeightThree P)
    {c : α} (hc : Coatom P c) (uniq : ∀ d, Coatom P d → d = c)
    (x : α) : Le P x c ↔ x ≠ P.top := by
  constructor
  · intro h hxt
    subst x
    exact topNotBelowCoatom P hc h
  · intro hxt
    obtain ⟨d, hd, hxd⟩ := coatomAbove P height hxt
    rw [uniq d hd] at hxd
    exact hxd

section Decidable

variable [DecidableEq α]

/-- The actual strict upper set predicate, executable on the finite list. -/
def aboveB (P : FiniteBoundedPoset α) (x y : α) : Bool :=
  P.leB x y && decide (x ≠ y)

theorem aboveBIff (P : FiniteBoundedPoset α) (x y : α) :
    aboveB P x y = true ↔ Lt P x y := by
  simp [aboveB, Lt, Le, Bool.and_eq_true_iff]

/-- The original, top-based Möbius recurrence, not a guessed coefficient. -/
def Mobius (P : FiniteBoundedPoset α) (mu : α → Int) : Prop :=
  mu P.top = 1 ∧ ∀ x, x ≠ P.top →
    mu x = -((P.elems.filter (aboveB P x)).map mu).sum

def target (P : FiniteBoundedPoset α) : α → Bool := fun x => decide (x ≠ P.top)
def LeafAllowed (P : FiniteBoundedPoset α) (mu : α → Int) (v : α) : Prop :=
  v ≠ P.top ∧ mu v ≠ 0

/-- A proof-relevant left-linear expression tree indexed by exact set-valued
    result; the right child of every internal node is a permissible principal
    downset. Starting with an empty leaf is permitted by Definition 3.1. -/
inductive LegalTree (P : FiniteBoundedPoset α) (mu : α → Int) :
    (α → Bool) → Type
  | empty : LegalTree P mu (fun _ => false)
  | add {s : α → Bool} (left : LegalTree P mu s) (v : α)
      (allowed : LeafAllowed P mu v)
      (disjoint : ∀ x, P.leB x v = true → s x = false) :
      LegalTree P mu (fun x => s x || P.leB x v)
  | sub {s : α → Bool} (left : LegalTree P mu s) (v : α)
      (allowed : LeafAllowed P mu v)
      (contained : ∀ x, P.leB x v = true → s x = true) :
      LegalTree P mu (fun x => s x && !P.leB x v)

theorem allowedPrincipal (P : FiniteBoundedPoset α) (mu : α → Int) (v : α)
    (hv : LeafAllowed P mu v) : Nonempty (LegalTree P mu (fun x => P.leB x v)) := by
  have h : LegalTree P mu (fun x => false || P.leB x v) :=
    LegalTree.add (LegalTree.empty (P := P) (mu := mu)) v hv (fun _ _ => rfl)
  exact ⟨by simpa using h⟩

end Decidable

#print axioms ltTrans
#print axioms botTopEqualAll
#print axioms aboveNonCoatom
#print axioms interiorAtomIsAtom
#print axioms aboveInteriorAtomCoatom
#print axioms coatomAbove
#print axioms coatomLeCoatom
#print axioms topNotBelowCoatom
#print axioms principalAtom
#print axioms principalCoatom
#print axioms uniqueCoatomCovers
#print axioms aboveBIff
#print axioms allowedPrincipal

end NCIHeight3.Poset
