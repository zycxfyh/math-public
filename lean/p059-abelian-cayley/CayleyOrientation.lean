import CayleyKneser
open scoped Pointwise
open Finset
namespace AbelianCayleyBound
variable {G:Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]

def Arrow (A:Finset G) (x y:G) : Prop := y-x∈A ∧ y≠x

def Adj (A:Finset G) (x y:G) : Prop := y-x∈A∪(-A) ∧ y≠x

theorem arrow_orientation (A:Finset G) (hs:A∩(-A)={0}) (x y:G) :
    (Adj A x y ↔ Arrow A x y ∨ Arrow A y x) ∧ ¬(Arrow A x y ∧ Arrow A y x) := by
  constructor
  · constructor
    · rintro ⟨h,hn⟩
      rcases mem_union.mp h with h|h
      · exact Or.inl ⟨h,hn⟩
      · obtain ⟨z,hz,hxy⟩:=mem_neg.mp h
        have hzxy:z=x-y:=by
          calc z=-(-z):=by simp
            _=-(y-x):=by rw [hxy]
            _=x-y:=neg_sub _ _
        exact Or.inr ⟨hzxy▸hz,Ne.symm hn⟩
    · rintro (h|h)
      · exact ⟨mem_union.mpr (Or.inl h.1),h.2⟩
      · exact ⟨mem_union.mpr (Or.inr (mem_neg.mpr ⟨x-y,h.1,neg_sub _ _⟩)),Ne.symm h.2⟩
  · rintro ⟨hxy,hyx⟩
    have H:y-x∈A∩(-A):=mem_inter.mpr ⟨hxy.1,mem_neg.mpr ⟨x-y,hyx.1,neg_sub _ _⟩⟩
    rw [hs] at H
    exact hxy.2 (sub_eq_zero.mp (mem_singleton.mp H))

inductive Walk (A:Finset G) : G→G→Nat→Prop
  | nil (x:G) : Walk A x x 0
  | snoc {x y z:G} {l:Nat} : Walk A x y l→Arrow A y z→Walk A x z (l+1)

theorem reach_walk (A:Finset G) (t:Nat) (x z:G) (hz:z∈reach A t) :
    ∃ l≤t, Walk A x (x+z) l := by
  induction t generalizing z with
  | zero =>
    have h:z=0:=by simpa [reach] using hz
    subst z
    exact ⟨0,Nat.zero_le _,by simpa using Walk.nil (A:=A) x⟩
  | succ t ih =>
    rw [reach_succ] at hz
    obtain ⟨a,ha,b,hb,rfl⟩:=mem_add.mp hz
    obtain ⟨l,hl,hW⟩:=ih a ha
    by_cases hb0:b=0
    · subst b
      exact ⟨l,by omega,by simpa using hW⟩
    · have hd:Arrow A (x+a) (x+(a+b)):=by
        constructor
        · rw [show x+(a+b)-(x+a)=b by abel]
          exact hb
        · intro H
          apply hb0
          have E:x+a+b=x+a:=by simpa [add_assoc] using H
          exact add_left_cancel (E.trans (add_zero _).symm)
      exact ⟨l+1,by omega,Walk.snoc hW hd⟩

-- Every inverse-pair splitting A with 0 included and no conflicting
-- nonzero directions gives a strong orientation and strict diameter bound.
-- Adj is the symmetric Cayley graph defined by A ∪ -A without loops.
theorem cayley_orientation_strict (A:Finset G) (h0:0∈A)
    (hs:A∩(-A)={0}) (hgen:AddSubgroup.closure (↑A:Set G)=⊤) :
    (∀ x y, (Adj A x y ↔ Arrow A x y ∨ Arrow A y x) ∧ ¬(Arrow A x y ∧ Arrow A y x)) ∧
    ∀ x y,∃ l≤steps (Fintype.card G) (A∪(-A)).card,Walk A x y l := by
  constructor
  · exact arrow_orientation A hs
  · intro x y
    have H:=reach_full_strict A h0 hgen
    have Hmem:y-x∈reach A (steps (Fintype.card G) (A∪(-A)).card):=by rw [H]; simp
    obtain ⟨l,hl,hW⟩:=reach_walk A _ x (y-x) Hmem
    have E:x+(y-x)=y:=by abel
    exact ⟨l,hl,E▸hW⟩

open Classical in
theorem neighbors_card (A:Finset G) (h0:0∈A) (x:G) :
    (univ.filter (Adj A x)).card+1=(A∪(-A)).card := by
  classical
  let B:=A∪(-A)
  have hB0:0∈B:=mem_union.mpr (Or.inl h0)
  have H : univ.filter (Adj A x)=x+ᵥ(B.erase 0):=by
    ext y
    simp only [mem_filter,mem_univ,true_and,Adj]
    constructor
    · rintro ⟨h,hn⟩
      apply mem_vadd_finset.mpr
      refine ⟨y-x,mem_erase.mpr ⟨fun h=>hn (sub_eq_zero.mp h),h⟩,?_⟩
      change x+(y-x)=y
      abel
    · intro h
      obtain ⟨a,ha,rfl⟩:=mem_vadd_finset.mp h
      obtain ⟨hn,hm⟩:=mem_erase.mp ha
      change x+a-x∈B ∧ x+a≠x
      constructor
      · simpa using hm
      · intro he
        exact hn (add_left_cancel (he.trans (add_zero _).symm))
  rw [H,card_vadd_finset,card_erase_of_mem hB0]
  change B.card-1+1=B.card
  have Hpos:=card_pos.mpr ⟨0,hB0⟩
  omega

#print axioms arrow_orientation
#print axioms reach_walk
#print axioms cayley_orientation_strict
#print axioms neighbors_card
end AbelianCayleyBound
