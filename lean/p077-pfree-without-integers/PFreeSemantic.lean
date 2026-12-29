import Mathlib.Data.Set.Insert
namespace PFreeSemantic
universe u
structure Ordinary (G:Type u) where
  zero : G
  one : G
  minusOne : G
  left : G → Set G
  right : G → Set G
  leftFirst : G → Prop
  rightFirst : G → Prop
  left_zero : left zero=∅
  right_zero : right zero=∅
  left_one : left one={zero}
  right_one : right one=∅
  left_minus : left minusOne=∅
  right_minus : right minusOne={zero}
  ext : ∀ x y, left x=left y→right x=right y→x=y
  wf : WellFounded (fun x y=>x∈left y ∨ x∈right y)
  left_rule : ∀ g, leftFirst g ↔ left g=∅ ∨ ∃ x∈left g, ¬rightFirst x
  right_rule : ∀ g, rightFirst g ↔ right g=∅ ∨ ∃ x∈right g, ¬leftFirst x

variable {G:Type u} (S:Ordinary G)
def Child (x y:G) : Prop := x∈S.left y ∨ x∈S.right y
def PreviousWin (g:G) : Prop := ¬S.leftFirst g ∧ ¬S.rightFirst g
inductive PFree : G→Prop
  | intro {g:G} : ¬PreviousWin S g → (∀ x, Child S x g→PFree x) → PFree g
def Hereditary (A:G→Prop) : Prop := ∀ g x, A g→Child S x g→A x

theorem zero_first : S.leftFirst S.zero ∧ S.rightFirst S.zero :=
  ⟨(S.left_rule _).mpr (Or.inl S.left_zero),(S.right_rule _).mpr (Or.inl S.right_zero)⟩

theorem zero_pfree : PFree S S.zero := by
  apply PFree.intro
  · intro h
    exact h.1 (zero_first S).1
  · intro x h
    simp [Child,S.left_zero,S.right_zero] at h

theorem both_singleton_previous {g:G} (hL:S.left g={S.zero}) (hR:S.right g={S.zero}) :
    PreviousWin S g := by
  have H:=zero_first S
  constructor
  · rw [S.left_rule,hL]
    simp [H.2]
  · rw [S.right_rule,hR]
    simp [H.1]

theorem one_pfree : PFree S S.one := by
  apply PFree.intro
  · intro h
    exact h.2 ((S.right_rule _).mpr (Or.inl S.right_one))
  · intro x h
    have hx:x=S.zero:=by simpa [Child,S.left_one,S.right_one] using h
    rw [hx]
    exact zero_pfree S

theorem one_ne_zero : S.one≠S.zero := by
  intro h
  have H:=S.left_one
  rw [h,S.left_zero] at H
  exact Set.empty_ne_singleton _ H

theorem subset_zero_cases (B:Set G) (h:∀ x∈B,x=S.zero) : B=∅ ∨ B={S.zero} := by
  classical
  by_cases hz:B=∅
  · exact Or.inl hz
  · obtain ⟨x,hx⟩:=Set.nonempty_iff_ne_empty.mpr hz
    have h0:=h x hx
    right
    ext y
    constructor
    · intro hy
      exact Set.mem_singleton_iff.mpr (h y hy)
    · intro hy
      have :=Set.mem_singleton_iff.mp hy
      rwa [this,←h0]

theorem literal_classification {g:G} (h:∀ x,Child S x g→x=S.zero) :
    g=S.zero ∨ g=S.one ∨ g=S.minusOne ∨ PreviousWin S g := by
  rcases subset_zero_cases S (S.left g) (fun x hx=>h x (Or.inl hx)) with hl|hl <;>
    rcases subset_zero_cases S (S.right g) (fun x hx=>h x (Or.inr hx)) with hr|hr
  · exact Or.inl (S.ext _ _ (hl.trans S.left_zero.symm) (hr.trans S.right_zero.symm))
  · exact Or.inr (Or.inr (Or.inl (S.ext _ _ (hl.trans S.left_minus.symm) (hr.trans S.right_minus.symm))))
  · exact Or.inr (Or.inl (S.ext _ _ (hl.trans S.left_one.symm) (hr.trans S.right_one.symm)))
  · exact Or.inr (Or.inr (Or.inr (both_singleton_previous S hl hr)))

theorem only_zero_of_pfree (A:G→Prop) (hA:Hereditary S A)
    (hNeg:A S.minusOne→A S.one) (hn:¬A S.one)
    {g:G} (hp:PFree S g) (hg:A g) : g=S.zero := by
  induction hp with
  | @intro g hprev hchild ih =>
    have H:∀ x,Child S x g→x=S.zero:=fun x hx=>ih x hx (hA g x hg hx)
    rcases literal_classification S H with h|h|h|h
    · exact h
    · exact False.elim (hn (h▸hg))
    · exact False.elim (hn (hNeg (h▸hg)))
    · exact False.elim (hprev h)

theorem hereditary_has_zero (A:G→Prop) (hA:Hereditary S A)
    (hne:∃g,A g) : A S.zero := by
  classical
  obtain ⟨g,hg⟩:=hne
  have H:∀ g,A g→A S.zero:=by
    intro g
    induction g using S.wf.induction with
    | h g ih =>
      intro hg
      by_cases hl:S.left g=∅ <;> by_cases hr:S.right g=∅
      · have E:=S.ext g S.zero (hl.trans S.left_zero.symm) (hr.trans S.right_zero.symm)
        exact E▸hg
      · obtain ⟨x,hx⟩:=Set.nonempty_iff_ne_empty.mpr hr
        exact ih x (Or.inr hx) (hA _ _ hg (Or.inr hx))
      · obtain ⟨x,hx⟩:=Set.nonempty_iff_ne_empty.mpr hl
        exact ih x (Or.inl hx) (hA _ _ hg (Or.inl hx))
      · obtain ⟨x,hx⟩:=Set.nonempty_iff_ne_empty.mpr hl
        exact ih x (Or.inl hx) (hA _ _ hg (Or.inl hx))
  exact H g hg

theorem literal_pfree_iff_zero (A:G→Prop) (hA:Hereditary S A)
    (hNeg:A S.minusOne→A S.one) (hn:¬A S.one) (hne:∃g,A g) (g:G) :
    A g ∧ PFree S g ↔ g=S.zero := by
  constructor
  · rintro ⟨hg,hp⟩
    exact only_zero_of_pfree S A hA hNeg hn hp hg
  · rintro rfl
    exact ⟨hereditary_has_zero S A hA hne,zero_pfree S⟩
def OutcomeGE (g h:G) : Prop :=
  (S.leftFirst h→S.leftFirst g) ∧ (¬S.rightFirst h→¬S.rightFirst g)
def RestrictedGE (add:G→G→G) (A:G→Prop) (g h:G) : Prop :=
  ∀ x, A x ∧ PFree S x → OutcomeGE S (add g x) (add h x)
theorem arbitrary_comparison (add:G→G→G) (hz:∀ g,add g S.zero=g)
    (A:G→Prop) (hA:Hereditary S A) (hNeg:A S.minusOne→A S.one)
    (hn:¬A S.one) (hne:∃g,A g) (g h:G) :
    RestrictedGE S add A g h ↔ OutcomeGE S g h := by
  constructor
  · intro H
    have H0: A S.zero ∧ PFree S S.zero:=(literal_pfree_iff_zero S A hA hNeg hn hne _).mpr rfl
    simpa [hz] using H _ H0
  · intro H x hx
    have E: x=S.zero:=(literal_pfree_iff_zero S A hA hNeg hn hne _).mp hx
    simpa [E,hz] using H
theorem eligible_comparison (add:G→G→G) (A:G→Prop)
    (hA:Hereditary S A) (hNeg:A S.minusOne→A S.one)
    (hn:¬A S.one) (hne:∃g,A g) (g h:G)
    (hg:A g ∧ PFree S g) (hh:A h ∧ PFree S h) :
    RestrictedGE S add A g h := by
  have H1: g=S.zero:=(literal_pfree_iff_zero S A hA hNeg hn hne _).mp hg
  have H2: h=S.zero:=(literal_pfree_iff_zero S A hA hNeg hn hne _).mp hh
  subst g;subst h
  intro x hx
  exact ⟨id,id⟩
#print axioms both_singleton_previous
#print axioms only_zero_of_pfree
#print axioms hereditary_has_zero
#print axioms literal_pfree_iff_zero
#print axioms arbitrary_comparison
#print axioms eligible_comparison
#print axioms one_ne_zero
#print axioms one_pfree
end PFreeSemantic
