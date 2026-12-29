/- The exceptional family over the two-element field has unordered basis parameters. -/
import FieldCoordinates
set_option autoImplicit false
namespace P029.FieldExtension
open P029.NativeCriterion P029.SplitRing P029.FixedRingIso P029.MarkingOrbits
open P029.FixedMarkingCount P029.HyperplaneStabilizers P029.IndependentCount

def indMark : Markings indT := ⟨indRho,indRho_inj,rfl⟩

noncomputable def pulled (m : Markings indT) (j : Fin 3) : H F :=
  (coord indMark m).symm (Pi.single j 1)

theorem pulled_eval (m : Markings indT) (j : Fin 3) :
    m.val (pulled m j) = basis j := by
  rw [← coord_apply indMark m, pulled,LinearEquiv.apply_symm_apply,basis_eq]
  rfl

theorem pulled_inj (m : Markings indT) : Function.Injective (pulled m) := by
  intro i j he
  have h := (coord indMark m).symm.injective he
  by_contra hn
  have hz := congrFun h i
  simp [hn] at hz

theorem pulled_is_basis (m : Markings indT) :
    ∃ b : Module.Basis (Fin 3) F (H F), ∀ i, b i = pulled m i := by
  refine ⟨(Pi.basisFun F (Fin 3)).map (coord indMark m).symm,?_⟩
  intro i
  simp [pulled,Pi.basisFun_apply]

theorem perm_all : Function.Surjective permutation := by
  have hi : Function.Injective permutation := by
    intro P Q he
    have he' (j : Fin 3) : P.val.mulVec (seed j) = Q.val.mulVec (seed j) := by
      rw [← seedTarget_spec,← seedTarget_spec]
      exact congrArg seed (congrArg (fun p : Equiv.Perm (Fin 3) => p j) he)
    apply Units.ext
    ext i j
    fin_cases j
    · simpa [seed,Matrix.mulVec,dotProduct,Fin.sum_univ_two] using congrFun (he' 0) i
    · simpa [seed,Matrix.mulVec,dotProduct,Fin.sum_univ_two] using congrFun (he' 1) i
  have hc : Nat.card (GL2 F) = Nat.card (Equiv.Perm (Fin 3)) := by
    rw [← Nat.card_congr independent_stab_equiv,independent_stabilizer_card,
      Nat.card_eq_fintype_card,Fintype.card_perm,Fintype.card_fin]
    decide
  exact ((Nat.bijective_iff_injective_and_card permutation).mpr ⟨hi,hc⟩).2

theorem ind_subset (m n : Markings indT) (h : FixedIso m.val n.val) :
    Set.range (pulled m) ⊆ Set.range (pulled n) := by
  obtain ⟨g,hg⟩ := (marking_iso_iff_stabilizer_orbit indT ind_line m n).mp h
  rintro _ ⟨j,rfl⟩
  refine ⟨seedTarget g.val.2 j,n.property.1 ?_⟩
  have eq : g.val.2.val * m.val (pulled m j) * (g.val.1⁻¹).val = n.val (pulled m j) :=
    congrArg (fun w : Markings indT => w.val (pulled m j)) hg
  rw [pulled_eval,← eq,pulled_eval,forced_permutation g.val g.property,← permBunit_val,
    perm_basis]

theorem pulled_ext (m : Markings indT) (a b : Mark F 3)
    (he : ∀ j, a (pulled m j) = b (pulled m j)) : a = b := by
  apply LinearMap.ext
  intro x
  let c := coord indMark m
  have hx : x = c x 0 • pulled m 0 + c x 1 • pulled m 1 + c x 2 • pulled m 2 := by
    apply c.injective
    simp only [pulled,← show c = coord indMark m from rfl,map_add,map_smul,
      LinearEquiv.apply_symm_apply]
    ext i
    fin_cases i <;> simp
  rw [hx,map_add,map_add,map_add,map_add,map_smul,map_smul,map_smul,map_smul,map_smul,
    map_smul,he,he,he]

theorem ind_iff (m n : Markings indT) : FixedIso m.val n.val ↔
    Set.range (pulled m) = Set.range (pulled n) := by
  constructor
  · rintro ⟨e⟩
    exact Set.Subset.antisymm (ind_subset m n ⟨e⟩) (ind_subset n m ⟨e.symm⟩)
  · intro he
    have hall (j : Fin 3) : ∃ i, pulled n i = pulled m j := by
      change pulled m j ∈ Set.range (pulled n)
      rw [← he]
      exact ⟨j,rfl⟩
    choose f hf using hall
    have hi : Function.Injective f := by
      intro i j h
      apply pulled_inj m
      rw [← hf,← hf,h]
    let p := Equiv.ofBijective f ((Nat.bijective_iff_injective_and_card f).mpr ⟨hi,rfl⟩)
    obtain ⟨Q,hQ⟩ := perm_all p
    let g : SpaceStab indT := ⟨((permBunit Q)⁻¹,Q),pack_stabilizes Q⟩
    apply (marking_iso_iff_stabilizer_orbit indT ind_line m n).mpr
    refine ⟨g,Subtype.ext (pulled_ext m _ _ ?_)⟩
    intro j
    change Q.val * m.val (pulled m j) * (((permBunit Q)⁻¹)⁻¹).val = n.val (pulled m j)
    have hp : seedTarget Q j = f j := congrArg (fun r : Equiv.Perm (Fin 3) => r j) hQ
    rw [pulled_eval,inv_inv,perm_basis,hp,← hf,pulled_eval]

theorem ind_onto (b : Module.Basis (Fin 3) F (H F)) :
    ∃ m : Markings indT, Set.range (pulled m) = Set.range b := by
  refine ⟨remark indMark b.equivFun,?_⟩
  apply congrArg Set.range
  funext j
  simp [pulled]

#print axioms pulled_is_basis
#print axioms ind_iff
#print axioms ind_onto
end P029.FieldExtension
