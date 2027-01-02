/-
Native word-alphabet degree grading for the tensor presentation.
For a homogeneous free basis, TensorAlgebra.equivFreeAlgebra followed
by FreeAlgebra.equivMonoidAlgebraFreeMonoid identifies actual tensors with
these finite supported words. The degree function here is their literal
total homological degree, not word length.
-/
module
public import Mathlib.LinearAlgebra.TensorAlgebra.Basis
public import Mathlib.Algebra.MonoidAlgebra.Grading

@[expose] public section
noncomputable section
namespace P032Taylor

variable {R X : Type} [CommRing R]

abbrev WordKey (X : Type) := Additive (FreeMonoid X)

def wordDegree (d : X → ℕ) (w : WordKey X) : ℕ :=
  (w.toMul.toList.map d).sum

def wordDegreeHom (d : X → ℕ) : WordKey X →+ ℕ where
  toFun := wordDegree d
  map_zero' := rfl
  map_add' a b := by
    change (((a.toMul*b.toMul).toList).map d).sum =
      (a.toMul.toList.map d).sum + (b.toMul.toList.map d).sum
    rw [FreeMonoid.toList_mul,List.map_append,List.sum_append]

def wordLengthHom : WordKey X →+ ℕ :=
  { toFun := fun w => w.toMul.length
    map_zero' := rfl
    map_add' a b := FreeMonoid.length_mul a.toMul b.toMul }

def wordBigrading (d : X → ℕ) :
    ℕ × ℕ → Submodule R (AddMonoidAlgebra R (WordKey X)) :=
  AddMonoidAlgebra.gradeBy R ((wordLengthHom (X:=X)).prod (wordDegreeHom d))

/-- Native free algebra isomorphism for any chosen basis of the total
graded free module, with the word basis realized by the standard monoid
algebra, not by an invented truncated algebra. -/
def tensorWordIso {M : Type} [AddCommGroup M] [Module R M] (b : Module.Basis X R M) :
    TensorAlgebra R M ≃ₐ[R] AddMonoidAlgebra R (WordKey X) :=
  (TensorAlgebra.equivFreeAlgebra b).trans
    ((FreeAlgebra.equivMonoidAlgebraFreeMonoid (R:=R) (X:=X)).trans
      (MonoidAlgebra.toAdditiveAlgEquiv R R (FreeMonoid X)))

/-- In positive homological degrees, length is bounded by total degree.
This excludes all higher word lengths from degrees 1--3 without any
finiteness assumption on the alphabet. -/
theorem list_length_le_degree (d : X → ℕ) (hd : ∀ x, 0 < d x) :
    ∀ l : List X, l.length ≤ (l.map d).sum := by
  intro l
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.length_cons,List.map_cons,List.sum_cons]
    have h := hd a
    omega

theorem word_length_le_degree (d : X → ℕ) (hd : ∀ x, 0 < d x) (w : WordKey X) :
    w.toMul.length ≤ wordDegree d w :=
  list_length_le_degree d hd w.toMul.toList

/-- The actual word shapes of total homological degree one, two and three. -/
theorem degree_one_shape (d : X → ℕ) (hd : ∀ x, 0 < d x)
    (w : WordKey X) (h : wordDegree d w=1) :
    ∃ a, w.toMul=FreeMonoid.of a ∧ d a=1 := by
  have hl := word_length_le_degree d hd w
  have hlen : w.toMul.length=1 := by
    by_contra hn
    have hz : w.toMul.length=0 := by omega
    have hw := FreeMonoid.length_eq_zero.mp hz
    simp [wordDegree,hw] at h
  obtain ⟨a,ha⟩ := FreeMonoid.length_eq_one.mp hlen
  refine ⟨a,ha,?_⟩
  simpa [wordDegree,ha] using h

theorem degree_two_shape (d : X → ℕ) (hd : ∀ x, 0 < d x)
    (w : WordKey X) (h : wordDegree d w=2) :
    (∃ a, w.toMul=FreeMonoid.of a ∧ d a=2) ∨
    (∃ a b, w.toMul=FreeMonoid.of a * FreeMonoid.of b ∧ d a=1 ∧ d b=1) := by
  have hl := word_length_le_degree d hd w
  have hlen : w.toMul.length=1 ∨ w.toMul.length=2 := by
    by_contra hn
    have hz : w.toMul.length=0 := by omega
    have hw := FreeMonoid.length_eq_zero.mp hz
    simp [wordDegree,hw] at h
  rcases hlen with hlen|hlen
  · obtain ⟨a,ha⟩ := FreeMonoid.length_eq_one.mp hlen
    exact Or.inl ⟨a,ha,by simpa [wordDegree,ha] using h⟩
  · obtain ⟨a,b,ha⟩ := FreeMonoid.length_eq_two.mp hlen
    have hs : d a+d b=2 := by simpa [wordDegree,ha,FreeMonoid.toList_mul] using h
    have hda := hd a
    have hdb := hd b
    exact Or.inr ⟨a,b,ha,by omega,by omega⟩

theorem degree_three_shape (d : X → ℕ) (hd : ∀ x, 0 < d x)
    (w : WordKey X) (h : wordDegree d w=3) :
    (∃ a, w.toMul=FreeMonoid.of a ∧ d a=3) ∨
    (∃ a b, w.toMul=FreeMonoid.of a * FreeMonoid.of b ∧ d a=1 ∧ d b=2) ∨
    (∃ a b, w.toMul=FreeMonoid.of a * FreeMonoid.of b ∧ d a=2 ∧ d b=1) ∨
    (∃ a b c, w.toMul=FreeMonoid.of a * FreeMonoid.of b * FreeMonoid.of c ∧
      d a=1 ∧ d b=1 ∧ d c=1) := by
  have hl := word_length_le_degree d hd w
  have hlen : w.toMul.length=1 ∨ w.toMul.length=2 ∨ w.toMul.length=3 := by
    by_contra hn
    have hz : w.toMul.length=0 := by omega
    have hw := FreeMonoid.length_eq_zero.mp hz
    simp [wordDegree,hw] at h
  rcases hlen with hlen|hlen|hlen
  · obtain ⟨a,ha⟩ := FreeMonoid.length_eq_one.mp hlen
    exact Or.inl ⟨a,ha,by simpa [wordDegree,ha] using h⟩
  · obtain ⟨a,b,ha⟩ := FreeMonoid.length_eq_two.mp hlen
    have hs : d a+d b=3 := by simpa [wordDegree,ha,FreeMonoid.toList_mul] using h
    have hda := hd a
    have hdb := hd b
    by_cases he : d a=1
    · exact Or.inr (Or.inl ⟨a,b,ha,he,by omega⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨a,b,ha,by omega,by omega⟩))
  · obtain ⟨a,b,c,ha⟩ := FreeMonoid.length_eq_three.mp hlen
    have hs : d a+d b+d c=3 := by
      simpa [wordDegree,ha,FreeMonoid.toList_mul,Nat.add_assoc] using h
    have hda := hd a
    have hdb := hd b
    have hdc := hd c
    exact Or.inr (Or.inr (Or.inr ⟨a,b,c,ha,by omega,by omega,by omega⟩))


abbrev Letter (d : X → ℕ) (n : ℕ) := {x : X // d x = n}
abbrev HomWord (d : X → ℕ) (n : ℕ) := {w : WordKey X // wordDegree d w = n}

def degreeTwoKey (d : X → ℕ) :
    Letter d 2 ⊕ (Letter d 1 × Letter d 1) → HomWord d 2
  | .inl a => ⟨Additive.ofMul (FreeMonoid.of a.val), by simp [wordDegree,a.property]⟩
  | .inr (a,b) => ⟨Additive.ofMul (FreeMonoid.of a.val * FreeMonoid.of b.val),
      by simp [wordDegree,FreeMonoid.toList_mul,a.property,b.property]⟩

/-- No length-one word can coincide with a two-letter word, even when
they have the same positive homological degree. -/
theorem degreeTwoKey_bijective (d : X → ℕ) (hd : ∀ x, 0<d x) :
    Function.Bijective (degreeTwoKey d) := by
  constructor
  · intro a b h
    have he : ((degreeTwoKey d a).val).toMul.toList =
        ((degreeTwoKey d b).val).toMul.toList := congrArg
          (fun q : HomWord d 2 => q.val.toMul.toList) h
    rcases a with a|⟨a,a'⟩ <;> rcases b with b|⟨b,b'⟩
    · change [a.val]=[b.val] at he
      simp only [List.cons.injEq, and_true] at he
      exact congrArg Sum.inl (Subtype.ext he)
    · change [a.val]=[b.val,b'.val] at he
      simp at he
    · change [a.val,a'.val]=[b.val] at he
      simp at he
    · change [a.val,a'.val]=[b.val,b'.val] at he
      simp only [List.cons.injEq, and_true] at he
      exact congrArg Sum.inr (Prod.ext (Subtype.ext he.1) (Subtype.ext he.2))
  · intro w
    rcases degree_two_shape d hd w.val w.property with ⟨a,ha,hdeg⟩|⟨a,b,ha,ha1,hb1⟩
    · refine ⟨.inl ⟨a,hdeg⟩,Subtype.ext ?_⟩
      change Additive.ofMul (FreeMonoid.of a)=w.val
      exact congrArg Additive.ofMul ha.symm
    · refine ⟨.inr (⟨a,ha1⟩,⟨b,hb1⟩),Subtype.ext ?_⟩
      change Additive.ofMul (FreeMonoid.of a * FreeMonoid.of b)=w.val
      exact congrArg Additive.ofMul ha.symm

def degreeTwoEquiv (d : X → ℕ) (hd : ∀ x, 0<d x) :
    (Letter d 2 ⊕ (Letter d 1 × Letter d 1)) ≃ HomWord d 2 :=
  Equiv.ofBijective _ (degreeTwoKey_bijective d hd)


abbrev DegreeThreeIndex (d : X → ℕ) :=
  Letter d 3 ⊕ ((Letter d 1 × (Letter d 2 ⊕ (Letter d 1 × Letter d 1))) ⊕
    (Letter d 2 × Letter d 1))

def degreeThreeKey (d : X → ℕ) : DegreeThreeIndex d → HomWord d 3
  | .inl a => ⟨Additive.ofMul (FreeMonoid.of a.val), by simp [wordDegree,a.property]⟩
  | .inr (.inl (a,.inl b)) =>
    ⟨Additive.ofMul (FreeMonoid.of a.val * FreeMonoid.of b.val),
      by simp [wordDegree,FreeMonoid.toList_mul,a.property,b.property]⟩
  | .inr (.inl (a,.inr (b,c))) =>
    ⟨Additive.ofMul (FreeMonoid.of a.val * FreeMonoid.of b.val * FreeMonoid.of c.val),
      by simp [wordDegree,FreeMonoid.toList_mul,a.property,b.property,c.property]⟩
  | .inr (.inr (a,b)) =>
    ⟨Additive.ofMul (FreeMonoid.of a.val * FreeMonoid.of b.val),
      by simp [wordDegree,FreeMonoid.toList_mul,a.property,b.property]⟩

theorem degreeThreeKey_bijective (d : X → ℕ) (hd : ∀ x, 0<d x) :
    Function.Bijective (degreeThreeKey d) := by
  constructor
  · intro a b h
    have he := congrArg (fun q : HomWord d 3 => q.val.toMul.toList) h
    rcases a with a|(⟨a,c|⟨c,e⟩⟩|⟨a,c⟩) <;>
      rcases b with b|(⟨b,f|⟨f,g⟩⟩|⟨b,f⟩)
    · change [a.val]=[b.val] at he
      simp only [List.cons.injEq, and_true] at he
      exact congrArg Sum.inl (Subtype.ext he)
    · change [a.val]=[b.val,f.val] at he
      simp at he
    · change [a.val]=[b.val,f.val,g.val] at he
      simp at he
    · change [a.val]=[b.val,f.val] at he
      simp at he
    · change [a.val,c.val]=[b.val] at he
      simp at he
    · change [a.val,c.val]=[b.val,f.val] at he
      simp only [List.cons.injEq, and_true] at he
      exact congrArg Sum.inr (congrArg Sum.inl (Prod.ext (Subtype.ext he.1) (congrArg Sum.inl (Subtype.ext he.2))))
    · change [a.val,c.val]=[b.val,f.val,g.val] at he
      simp at he
    · change [a.val,c.val]=[b.val,f.val] at he
      have hh : a.val=b.val := (List.cons.inj he).1
      have ha := a.property
      have hb := b.property
      rw [hh] at ha
      omega
    · change [a.val,c.val,e.val]=[b.val] at he
      simp at he
    · change [a.val,c.val,e.val]=[b.val,f.val] at he
      simp at he
    · change [a.val,c.val,e.val]=[b.val,f.val,g.val] at he
      simp only [List.cons.injEq, and_true] at he
      exact congrArg Sum.inr (congrArg Sum.inl (Prod.ext (Subtype.ext he.1) (congrArg Sum.inr (Prod.ext (Subtype.ext he.2.1) (Subtype.ext he.2.2)))))
    · change [a.val,c.val,e.val]=[b.val,f.val] at he
      simp at he
    · change [a.val,c.val]=[b.val] at he
      simp at he
    · change [a.val,c.val]=[b.val,f.val] at he
      have hh : a.val=b.val := (List.cons.inj he).1
      have ha := a.property
      have hb := b.property
      rw [hh] at ha
      omega
    · change [a.val,c.val]=[b.val,f.val,g.val] at he
      simp at he
    · change [a.val,c.val]=[b.val,f.val] at he
      simp only [List.cons.injEq, and_true] at he
      exact congrArg Sum.inr (congrArg Sum.inr (Prod.ext (Subtype.ext he.1) (Subtype.ext he.2)))
  · intro w
    rcases degree_three_shape d hd w.val w.property with
      ⟨a,ha,hdeg⟩|⟨a,b,ha,ha1,hb2⟩|⟨a,b,ha,ha2,hb1⟩|⟨a,b,c,ha,ha1,hb1,hc1⟩
    · refine ⟨.inl ⟨a,hdeg⟩,Subtype.ext ?_⟩
      change Additive.ofMul (FreeMonoid.of a)=w.val
      exact congrArg Additive.ofMul ha.symm
    · refine ⟨.inr (.inl (⟨a,ha1⟩,.inl ⟨b,hb2⟩)),Subtype.ext ?_⟩
      change Additive.ofMul (FreeMonoid.of a * FreeMonoid.of b)=w.val
      exact congrArg Additive.ofMul ha.symm
    · refine ⟨.inr (.inr (⟨a,ha2⟩,⟨b,hb1⟩)),Subtype.ext ?_⟩
      change Additive.ofMul (FreeMonoid.of a * FreeMonoid.of b)=w.val
      exact congrArg Additive.ofMul ha.symm
    · refine ⟨.inr (.inl (⟨a,ha1⟩,.inr (⟨b,hb1⟩,⟨c,hc1⟩))),Subtype.ext ?_⟩
      change Additive.ofMul (FreeMonoid.of a * FreeMonoid.of b * FreeMonoid.of c)=w.val
      exact congrArg Additive.ofMul ha.symm

def degreeThreeEquiv (d : X → ℕ) (hd : ∀ x, 0<d x) :
    DegreeThreeIndex d ≃ HomWord d 3 :=
  Equiv.ofBijective _ (degreeThreeKey_bijective d hd)

end P032Taylor
