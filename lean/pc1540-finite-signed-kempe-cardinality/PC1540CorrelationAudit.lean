import PC1540Correlation
namespace PC1540
open scoped BigOperators

def edgeR (a b : Bool) : Prop := a ≠ b

theorem edgeProper (f : Bool → Colour) : Proper edgeR f ↔ f false ≠ f true := by
  constructor
  · intro h
    exact h false true (by change false ≠ true; decide)
  · intro h a b he
    cases a <;> cases b <;> simp [edgeR] at he
    · exact h
    · exact Ne.symm h

theorem edgeReach (f : Bool → Colour) :
    InComponent edgeR (first f) false true ↔ (f false).1 = (f true).1 := by
  constructor
  · exact component_first_const
  · intro h
    exact Relation.ReflTransGen.refl.tail ⟨by change false ≠ true; decide,h⟩

def boolPair : (Bool → Colour) ≃ Colour × Colour where
  toFun := fun f => (f false,f true)
  invFun := fun p b => if b then p.2 else p.1
  left_inv := by intro f; funext b; cases b <;> rfl
  right_inv := by rintro ⟨a,b⟩; rfl

def edgeCentered : Int := ∑ p : Colour × Colour,
  if p.1 ≠ p.2 then centered p.1 p.2 else 0

def edgeSigned : Int := ∑ p : Colour × Colour,
  if p.1 ≠ p.2 then
    if p.1.1 = p.2.1 then sign p.1.2 p.2.2 else 0
  else 0

def edgeUnsigned : Int := ∑ p : Colour × Colour,
  if p.1 ≠ p.2 then if p.1.1 = p.2.1 then 1 else 0 else 0

def edgeTotal : Int := ∑ p : Colour × Colour, if p.1 ≠ p.2 then 1 else 0

theorem actual_edge_centered :
    moment edgeR (fun f => centered (f false) (f true)) = edgeCentered := by
  classical
  letI : DecidableEq Bool := fun a b => Classical.propDecidable (a = b)
  unfold moment edgeCentered
  apply Fintype.sum_equiv boolPair
  intro f
  by_cases he : f false = f true <;> simp [weighted,edgeProper,boolPair,he]

theorem actual_edge_signed :
    moment edgeR (signedConnected edgeR false true) = edgeSigned := by
  classical
  letI : DecidableEq Bool := fun a b => Classical.propDecidable (a = b)
  unfold moment edgeSigned
  apply Fintype.sum_equiv boolPair
  intro f
  by_cases he : f false = f true <;> by_cases hs : (f false).1 = (f true).1 <;>
    simp [weighted,edgeProper,edgeReach,boolPair,signedConnected,charTwo,he,hs]

theorem concrete_pair_counts :
    edgeTotal = 12 ∧ edgeCentered = -12 ∧ edgeSigned = -4 ∧ edgeUnsigned = 4 := by
  decide +kernel

theorem actual_edge_counts :
    moment edgeR (fun f => centered (f false) (f true)) = -12 ∧
    moment edgeR (signedConnected edgeR false true) = -4 := by
  rw [actual_edge_centered,actual_edge_signed]
  exact ⟨concrete_pair_counts.2.1,concrete_pair_counts.2.2.1⟩

theorem native_edge_identity :
    moment edgeR (fun f => centered (f false) (f true)) =
    3 * moment edgeR (signedConnected edgeR false true) :=
  finite_signed_connectivity_identity edgeR (fun _ _ h => Ne.symm h) false true

end PC1540
namespace IndependentPC1540
open PC1540
variable {V : Type*} [Fintype V]

theorem exact_finite_counts (r : V → V → Prop) (h : ∀ a b, r a b → r b a)
    (u v : V) :
    4 * ((goodSubset r (fun f => f u = f v)).card : Int) - (goodSet r).card =
    3 * (((goodSubset r (fun f => Relation.ReflTransGen
          (fun a b => r a b ∧ (f a).1 = (f b).1) u v ∧ (f u).2 = (f v).2)).card : Int) -
      (goodSubset r (fun f => Relation.ReflTransGen
          (fun a b => r a b ∧ (f a).1 = (f b).1) u v ∧ (f u).2 ≠ (f v).2)).card) :=
  finite_count_identity r h u v

end IndependentPC1540
#print axioms PC1540.component_first_const
#print axioms PC1540.flip_involutive
#print axioms PC1540.flip_proper_iff
#print axioms PC1540.three_characters
#print axioms PC1540.centered_moment
#print axioms PC1540.disconnected_moment_zero
#print axioms PC1540.second_moment_eq_signed
#print axioms PC1540.finite_signed_connectivity_identity
#print axioms PC1540.moment_eq_sum
#print axioms PC1540.centered_count
#print axioms PC1540.signed_count
#print axioms PC1540.finite_count_identity
#print axioms PC1540.actual_edge_centered
#print axioms PC1540.actual_edge_signed
#print axioms PC1540.concrete_pair_counts
#print axioms PC1540.actual_edge_counts
#print axioms PC1540.native_edge_identity
#print axioms IndependentPC1540.exact_finite_counts
