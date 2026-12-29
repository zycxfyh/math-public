import PFreeSemantic
namespace PFreeSemantic

#check @literal_pfree_iff_zero
#check @arbitrary_comparison
#check @eligible_comparison

theorem pfree_recursion {G:Type} (S:Ordinary G) (g:G) :
    PFree S g ↔ ¬ PreviousWin S g ∧ ∀ x, Child S x g → PFree S x := by
  constructor
  · intro h
    cases h with
    | intro a b => exact ⟨a,b⟩
  · rintro ⟨a,b⟩
    exact PFree.intro a b

-- The four day<=1 literal forms, with set-valued moves and actual misere outcomes.
inductive DayOne
  | zero | one | minus | star
  deriving DecidableEq

def testLeft : DayOne → Set DayOne
  | .zero | .minus => ∅
  | .one | .star => {.zero}

def testRight : DayOne → Set DayOne
  | .zero | .one => ∅
  | .minus | .star => {.zero}

def testRank : DayOne → Nat
  | .zero => 0
  | _ => 1

theorem no_empty_singleton : (∅ : Set DayOne)≠{DayOne.zero}:=by
  intro h
  have hm:DayOne.zero∈({DayOne.zero}:Set DayOne):=by simp
  rw [←h] at hm
  exact hm

def testForm : Ordinary DayOne where
  zero := .zero
  one := .one
  minusOne := .minus
  left := testLeft
  right := testRight
  leftFirst := fun g=>g=.zero ∨ g=.minus
  rightFirst := fun g=>g=.zero ∨ g=.one
  left_zero := rfl
  right_zero := rfl
  left_one := rfl
  right_one := rfl
  left_minus := rfl
  right_minus := rfl
  ext := by
    intro x y hx hy
    cases x <;> cases y <;> simp_all [testLeft,testRight] <;> first | exact no_empty_singleton hx | exact no_empty_singleton hy
  wf := by
    apply Subrelation.wf _ (measure testRank).wf
    intro x y h
    change testRank x<testRank y
    cases x <;> cases y <;> simp_all [testLeft,testRight,testRank]
  left_rule := by
    intro g
    cases g <;> simp [testLeft,testRight]
  right_rule := by
    intro g
    cases g <;> simp [testRight,testLeft]

theorem zero_only_fixture :
    ∀ g, (g=DayOne.zero ∧ PFree testForm g) ↔ g=DayOne.zero := by
  apply literal_pfree_iff_zero
  · intro g x hg hx
    subst g
    simp [Child,testForm,testLeft,testRight] at hx
  · intro h
    cases h
  · intro h
    cases h
  · exact ⟨.zero,rfl⟩

theorem star_not_pfree : ¬PFree testForm DayOne.star := by
  intro h
  exact ((pfree_recursion testForm _).mp h).1 (both_singleton_previous testForm rfl rfl)

theorem one_nonzero_pfree : DayOne.one≠DayOne.zero ∧ PFree testForm DayOne.one :=
  ⟨one_ne_zero testForm,one_pfree testForm⟩

#print axioms pfree_recursion
#print axioms testForm
#print axioms zero_only_fixture
#print axioms star_not_pfree
#print axioms one_nonzero_pfree
#print axioms literal_pfree_iff_zero
#print axioms arbitrary_comparison
#print axioms eligible_comparison
end PFreeSemantic
