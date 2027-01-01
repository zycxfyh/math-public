/-
  The rational example and two positive tests of the logical hypotheses.
-/
module
public import P032Products
public import P032Taylor

@[expose] public section
noncomputable section
namespace P032Taylor
open Origin

/-- Over the rational local ring, there is no compatible pair of weight-one
projections even if the arity-two maps are allowed to vary as in SplitData. -/
theorem no_rational_split :
    ¬ Nonempty (SplitData (IsLocalRing.residue Local) (Xloc 0) (Xloc 1) (Xloc 2)) :=
  no_split_data local_regular _ (residue_var 0) (residue_var 1) (residue_var 2)

/-- This natural projection onto the last two basis directions kills the product
line. Together with the identity in degree three it passes exactly the two fibre
tests. No change of lifts can make the differential compatible with both tests. -/
def dropFirst (R : Type) [CommRing R] : Three R →ₗ[R] Three R where
  toFun a := (0,a.2)
  map_add' a b := by simp
  map_smul' t a := by simp

theorem fibre_without_closure {R k : Type} [CommRing R] [Field k] {x y z : R}
    (h : Regular x y z) (π : R →+* k) (hx : π x=0) (hy : π y=0) :
    (∀ u v, reduce π (dropFirst R (mul₁₁ x y u v))=0) ∧
    (∀ t, π (t-t) ∈ products₃ π x y) ∧
    ¬ (∀ t, dropFirst R (D₃ x y z t)=D₃ x y z t) := by
  have a : ∀ u v, reduce π (dropFirst R (mul₁₁ x y u v))=0 := by
    intro u v
    change reduce π (0,(mul₁₁ x y u v).2) = 0
    simp [reduce,mul₁₁,hx,hy]
  have b : ∀ t, π (t-t) ∈ products₃ π x y := by simp
  exact ⟨a,b,fun c => no_unary_lifts h π hx hy
    ⟨⟨dropFirst R,LinearMap.id,a,b,c⟩⟩⟩

theorem closure_without_product_test {R k : Type} [CommRing R] [Field k] (x y z : R)
    (π : R →+* k) :
    (∀ t, (LinearMap.id : Three R →ₗ[R] Three R) (D₃ x y z t) = D₃ x y z t) ∧
    (∀ t, π (t-t) ∈ products₃ π x y) ∧
    reduce π (mul₁₁ x y (e₁ R) (e₂ R)) ≠ 0 := by
  refine ⟨fun _ => rfl, by simp, ?_⟩
  rw [first_product]
  intro e
  have h : π 1=0 := congrArg (fun v : Three k => v.1) e
  rw [map_one] at h
  exact one_ne_zero h

/-- All nontrivial positive-degree DG identities, and the reduced product table,
specialized to the actual localized polynomial ring. -/
theorem rational_dg_identities :
    let x := Xloc 0
    let y := Xloc 1
    let z := Xloc 2
    let π := IsLocalRing.residue Local
    (∀ a, π (D₁ x y z a)=0) ∧
    (∀ b, reduce π (D₂ x y z b)=0) ∧
    (∀ t, reduce π (D₃ x y z t)=0) ∧
    (∀ a, mul₁₁ x y a a=0) ∧
    (∀ a b, mul₁₁ x y a b = -mul₁₁ x y b a) ∧
    (∀ a b c, mul₁₂ x y c (mul₁₁ x y a b) = mul₁₂ x y a (mul₁₁ x y b c)) ∧
    (∀ a b, D₂ x y z (mul₁₁ x y a b) = D₁ x y z a • b - D₁ x y z b • a) ∧
    (∀ a b, D₃ x y z (mul₁₂ x y a b) = D₁ x y z a • b - mul₁₁ x y a (D₂ x y z b)) ∧
    (∀ a t, D₁ x y z a * t - mul₁₂ x y a (D₃ x y z t) = 0) ∧
    (∀ a b, mul₁₂ x y (D₂ x y z a) b + mul₁₂ x y (D₂ x y z b) a = 0) ∧
    (∀ u v, reduce π (mul₁₁ x y u v) =
      (π u.1 * π v.2.1 - π u.2.1 * π v.1,0,0)) ∧
    (∀ u v, π (mul₁₂ x y u v) = 0) := by
  obtain ⟨h₁,h₂,h₃⟩ := minimal (IsLocalRing.residue Local) _ _ _
    (residue_var 0) (residue_var 1) (residue_var 2)
  exact ⟨h₁,h₂,h₃,alternating _ _,skew _ _,associative _ _,leibniz₁₁ _ _ _,
    leibniz₁₂ _ _ _,leibniz₁₃ _ _ _,leibniz₂₂ _ _ _,
    fibre₁₁ _ _ _ (residue_var 0) (residue_var 1),fibre₁₂ _ _ _ (residue_var 0) (residue_var 1)⟩

/-- Even after any change of module coordinates, no surjective functional
kills a nonzero scalar multiple of the column. In particular, the image cannot
lie in a direct summand with a free complement of rank one. -/
theorem no_rational_hyperplane {M : Type} [AddCommGroup M] [Module Local M]
    (e : Three Local ≃ₗ[Local] M) (q : M →ₗ[Local] Local) (hq : Function.Surjective q)
    {t : Local} (ht : t ≠ 0) :
    q (e (D₃ (Xloc 0) (Xloc 1) (Xloc 2) t)) ≠ 0 :=
  no_hyperplane local_regular (IsLocalRing.residue Local) (residue_var 0) (residue_var 1)
    (residue_var 2) e q hq ht

end P032Taylor
