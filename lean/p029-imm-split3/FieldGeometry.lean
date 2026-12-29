/- The geometric parameter sets and their bijections with the native quotients. -/
import FieldCatalog
import FieldPlanes
import FieldTrace
import FieldUnordered
set_option autoImplicit false
namespace P029.FieldExtension
open P029.NativeCriterion P029.NativeHyperplanes P029.NativeNormalForms P029.SplitRing
open P029.FixedRingIso P029.MarkingOrbits P029.FixedMarkingCount P029.HyperplaneStabilizers
open P029.HyperplaneClassCounts P029.HyperplaneExhaustive P029.ThreeTwoClassification
open P029.DependentStab P029.DependentCount P029.ExhaustiveNormalForms P029.ActualCases
variable {k : Type*} [Field k]

open P029.ArbitraryField P029.IndependentCount

noncomputable def parameters {u : ℕ} {T : Submodule k (Rect k u)} {S : Type*}
    (hL : ∀ w : W k, w ≠ 0 → LineRealized (↑T : Set (Rect k u)) w)
    (f : Markings T → S)
    (he : ∀ m n, FixedIso m.val n.val ↔ f m = f n)
    (hs : Function.Surjective f) : FixedClasses T ≃ S := by
  have equiv (m n : Markings T) :
      (MulAction.orbitRel (SpaceStab T) (Markings T)).r m n ↔ f m = f n := by
    rw [eq_comm,← he,marking_iso_iff_stabilizer_orbit _ hL]
    rfl
  let g : FixedClasses T → S := Quotient.lift f (fun m n h => (equiv m n).mp h)
  refine Equiv.ofBijective g ⟨?_,?_⟩
  · intro x y h
    induction x using Quotient.inductionOn with | _ m =>
      induction y using Quotient.inductionOn with | _ n =>
        exact Quotient.sound ((equiv m n).mpr h)
  · intro s
    obtain ⟨m,h⟩ := hs s
    exact ⟨Quotient.mk _ m,h⟩

abbrev Plane (k : Type*) [Field k] := {P : Submodule k (H k) // Module.finrank k P = 2}
abbrev OrderedPlanes (k : Type*) [Field k] :=
  {p : Submodule k (H k) × Submodule k (H k) //
    Module.finrank k p.1 = 2 ∧ Module.finrank k p.2 = 2 ∧ p.1 ≠ p.2}

noncomputable def triPair (m : Markings (Tri k)) : OrderedPlanes k :=
  let c := coord upperMark m
  ⟨(plane c 0,plane c 2),plane_dim c 0,plane_dim c 2,plane_ne c⟩

noncomputable def orderedEquiv (k : Type*) [Field k] : FixedClasses (Tri k) ≃ OrderedPlanes k :=
  parameters triLine triPair (by
    intro m n
    simp only [tri_iff,Subtype.ext_iff,triPair,Prod.mk.injEq]
  ) (by
    rintro ⟨⟨P,Q⟩,hp,hq,hn⟩
    obtain ⟨m,hm,hq'⟩ := tri_onto P Q hp hq hn
    exact ⟨m,Subtype.ext (Prod.ext hm hq')⟩)

noncomputable def depPlane (m : Markings (Dep k)) : Plane k :=
  ⟨plane (coord depMark m) 2,plane_dim _ _⟩

noncomputable def planeEquiv (k : Type*) [Field k] : FixedClasses (Dep k) ≃ Plane k :=
  parameters depLine depPlane (by
    intro m n
    rw [dep_iff,Subtype.ext_iff]
    rfl
  ) (by
    rintro ⟨P,hp⟩
    obtain ⟨m,h⟩ := dep_onto P hp
    exact ⟨m,Subtype.ext h⟩)

def ray (f : H k → k) : Set (H k → k) :=
  {g | ∃ r : k, r ≠ 0 ∧ ∀ x, g x = r * f x}

theorem ray_iff (f g : H k → k) :
    ray f = ray g ↔ ∃ r : k, r ≠ 0 ∧ ∀ x, g x = r * f x := by
  constructor
  · intro h
    change g ∈ ray f
    rw [h]
    exact ⟨1,one_ne_zero,fun x => (one_mul _).symm⟩
  · rintro ⟨r,hr,h⟩
    ext p
    constructor
    · rintro ⟨a,ha,he⟩
      refine ⟨a/r,div_ne_zero ha hr,?_⟩
      intro x
      rw [he,h,← mul_assoc,div_mul_cancel₀ a hr]
    · rintro ⟨a,ha,he⟩
      refine ⟨a*r,mul_ne_zero ha hr,?_⟩
      intro x
      rw [he,h,mul_assoc]

abbrev FormRays (k : Type*) [Field k] :=
  {S : Set (H k → k) // ∃ c : AutH k, S = ray (fun x => splitForm (c x))}

noncomputable def traceRay (m : Markings (Tr k)) : FormRays k :=
  ⟨ray (fun x => (m.val x).det),coord traceMark m,congrArg ray (funext (trace_det m))⟩

noncomputable def formEquiv (k : Type*) [Field k] : FixedClasses (Tr k) ≃ FormRays k :=
  parameters trLine traceRay (by
    intro m n
    rw [trace_iff,Subtype.ext_iff]
    exact (ray_iff (fun x => (m.val x).det) (fun x => (n.val x).det)).symm
  ) (by
    rintro ⟨_,c,rfl⟩
    obtain ⟨m,hm⟩ := trace_onto c
    exact ⟨m,Subtype.ext (congrArg ray (funext hm))⟩)

abbrev Unordered := {S : Set (H F) // ∃ b : Module.Basis (Fin 3) F (H F), S = Set.range b}

noncomputable def basisSet (m : Markings indT) : Unordered := by
  refine ⟨Set.range (pulled m),?_⟩
  obtain ⟨b,h⟩ := pulled_is_basis m
  exact ⟨b,congrArg Set.range (funext (fun i => (h i).symm))⟩

noncomputable def unorderedEquiv : FixedClasses indT ≃ Unordered :=
  parameters ind_line basisSet (by
    intro m n
    rw [ind_iff,Subtype.ext_iff]
    rfl
  ) (by
    rintro ⟨_,b,rfl⟩
    obtain ⟨m,h⟩ := ind_onto b
    exact ⟨m,Subtype.ext h⟩)

/-- The first and last points index the regular module and its linear dual. -/
abbrev MiddleTwo (k : Type*) [Field k] := OrderedPlanes k ⊕ FormRays k
abbrev Geometric (k : Type*) [Field k] :=
  Unit ⊕ (MiddleTwo k ⊕ (Plane k ⊕ Unit))
abbrev GeometricBinary (k : Type*) [Field k] :=
  Unit ⊕ (MiddleTwo k ⊕ ((Unordered ⊕ Plane F) ⊕ Unit))

noncomputable def pairAndForm (k : Type*) [Field k] : GoodClasses k 2 ≃ MiddleTwo k :=
  (twoClassification k).symm.trans (Equiv.sumCongr (orderedEquiv k) (formEquiv k))

noncomputable def geometry (h : Nat.card k ≠ 2) : Index k ≃ Geometric k :=
  Equiv.sumCongr (Equiv.refl _) (Equiv.sumCongr (pairAndForm k)
    (Equiv.sumCongr ((threeClassification h).symm.trans (planeEquiv k)) (Equiv.refl _)))

/-- In the exceptional summand, identify the coefficient field with the prime field.
    This is coefficient transport. It does not quotient by changes of radical labels. -/
noncomputable def geometryBinary (h : Nat.card k = 2) : Index k ≃ GeometricBinary k := by
  let : Finite k := Nat.finite_of_card_ne_zero (by rw [h]; decide)
  letI := Fintype.ofFinite k
  have hc : Fintype.card k = 2 := by rw [← Nat.card_eq_fintype_card,h]
  let e := ZMod.ringEquivOfPrime k Nat.prime_two hc
  let eb := ((P029.FieldTransport.classes e 3).symm.trans binary_three_two_classes_equiv.symm).trans
    (Equiv.sumCongr unorderedEquiv (planeEquiv F))
  exact Equiv.sumCongr (Equiv.refl _) (Equiv.sumCongr (pairAndForm k)
    (Equiv.sumCongr eb (Equiv.refl _)))

#print axioms orderedEquiv
#print axioms formEquiv
#print axioms planeEquiv
#print axioms unorderedEquiv
#print axioms geometry
#print axioms geometryBinary
end P029.FieldExtension
