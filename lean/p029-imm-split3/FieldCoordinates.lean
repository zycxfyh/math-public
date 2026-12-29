/- Recover linear coordinates on the fixed radical from a marking. -/
import FieldMiddle
set_option autoImplicit false
namespace P029.FieldExtension
open P029.NativeCriterion P029.NativeHyperplanes P029.NativeNormalForms P029.SplitRing
open P029.FixedRingIso P029.MarkingOrbits P029.FixedMarkingCount P029.HyperplaneStabilizers
open P029.HyperplaneClassCounts P029.HyperplaneExhaustive P029.ThreeTwoClassification
open P029.DependentStab P029.DependentCount P029.ExhaustiveNormalForms P029.ActualCases
variable {k : Type*} [Field k]

abbrev AutH (k : Type*) [Field k] := H k ≃ₗ[k] H k
variable {u : ℕ} {T : Submodule k (Rect k u)}

noncomputable def coord (m₀ m : Markings T) : AutH k :=
  (markingEquiv T m).trans (markingEquiv T m₀).symm

theorem coord_apply (m₀ m : Markings T) (h : H k) :
    m₀.val (coord m₀ m h) = m.val h :=
  congrArg Subtype.val ((markingEquiv T m₀).apply_symm_apply (markingEquiv T m h))

def remark (m₀ : Markings T) (c : AutH k) : Markings T :=
  ⟨m₀.val.comp c.toLinearMap,m₀.property.1.comp c.injective,by
    refine Eq.trans ?_ m₀.property.2
    ext A
    constructor
    · rintro ⟨x,rfl⟩; exact ⟨c x,rfl⟩
    · rintro ⟨x,rfl⟩; exact ⟨c.symm x,congrArg m₀.val (c.apply_symm_apply x)⟩⟩

@[simp] theorem coord_remark (m₀ : Markings T) (c : AutH k) :
    coord m₀ (remark m₀ c) = c := by
  ext h i
  exact congrFun (m₀.property.1 (coord_apply m₀ (remark m₀ c) h)) i

theorem linearExpansion (c : AutH k) (x : H k) (i : Fin 3) :
    c x i = x 0 * c (Pi.single 0 1) i + x 1 * c (Pi.single 1 1) i
      + x 2 * c (Pi.single 2 1) i := by
  have hx : x = x 0 • Pi.single 0 1 + x 1 • Pi.single 1 1 + x 2 • Pi.single 2 1 := by
    ext j; fin_cases j <;> simp
  conv => lhs; rw [hx,map_add,map_add,map_smul,map_smul,map_smul]
  rfl

def normalMatrix (c : AutH k) : M33 k := Matrix.of fun i j => c (Pi.single j 1) i

theorem normal_unit (c : AutH k) : IsUnit (normalMatrix c) := by
  have he (x : H k) : (normalMatrix c).mulVec x = c x := by
    ext i
    rw [linearExpansion c x i]
    simp [normalMatrix,Matrix.mulVec,dotProduct,Fin.sum_univ_three,mul_comm]
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro x y h
  exact c.injective (by rw [he,he] at h; exact h)

def plane (c : AutH k) (i : Fin 3) : Submodule k (H k) :=
  (LinearMap.comp (LinearMap.proj i) c.toLinearMap).ker

@[simp] theorem plane_mem (c : AutH k) (i : Fin 3) (x : H k) :
    x ∈ plane c i ↔ c x i = 0 := Iff.rfl

theorem plane_dim (c : AutH k) (i : Fin 3) :
    Module.finrank k (plane c i) = 2 := by
  let f : H k →ₗ[k] k := (LinearMap.proj i).comp c.toLinearMap
  have hs : Function.Surjective f := by
    intro b
    refine ⟨c.symm (Pi.single i b),?_⟩
    change c (c.symm (Pi.single i b)) i = b
    simp
  have h := f.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs,finrank_top] at h
  change Module.finrank k f.ker = 2
  have hdim : Module.finrank k (H k) = 3 := by simp [H]
  rw [hdim,Module.finrank_self] at h
  exact Nat.add_left_cancel (show 1 + Module.finrank k f.ker = 1 + 2 from h)

theorem plane_ne (c : AutH k) : plane c 0 ≠ plane c 2 := by
  intro he
  have h : c.symm (Pi.single 0 1) ∈ plane c 2 := by simp
  rw [← he] at h
  simp at h

theorem equation (P : Submodule k (H k)) (hd : Module.finrank k P = 2) :
    ∃ f : H k →ₗ[k] k, ∀ x, x ∈ P ↔ f x = 0 := by
  have hd' := P.finrank_quotient_add_finrank
  have hq : Module.finrank k (H k ⧸ P) = Module.finrank k k := by
    rw [hd] at hd'
    simp [H] at hd' ⊢
    omega
  let e : (H k ⧸ P) ≃ₗ[k] k := LinearEquiv.ofFinrankEq _ _ hq
  refine ⟨e.toLinearMap.comp P.mkQ,?_⟩
  intro x
  change x ∈ P ↔ e (P.mkQ x) = 0
  rw [← e.map_zero,e.injective.eq_iff]
  exact (Submodule.Quotient.mk_eq_zero P).symm

theorem realize_pair (P Q : Submodule k (H k))
    (hp : Module.finrank k P = 2) (hq : Module.finrank k Q = 2) (hne : P ≠ Q) :
    ∃ c : AutH k, plane c 0 = P ∧ plane c 2 = Q := by
  classical
  obtain ⟨f,hf⟩ := equation P hp
  obtain ⟨g,hg⟩ := equation Q hq
  have hpq : ¬ P ≤ Q := fun h => hne (Submodule.eq_of_le_of_finrank_eq h (hp.trans hq.symm))
  have hqp : ¬ Q ≤ P := fun h => hne (Submodule.eq_of_le_of_finrank_eq h (hq.trans hp.symm)).symm
  obtain ⟨x,hx,hxn⟩ := Set.not_subset.mp (show ¬ (Q : Set (H k)) ⊆ P from hqp)
  obtain ⟨z,hz,hzn⟩ := Set.not_subset.mp (show ¬ (P : Set (H k)) ⊆ Q from hpq)
  have fx : f x ≠ 0 := mt (hf x).mpr hxn
  have gz : g z ≠ 0 := mt (hg z).mpr hzn
  have fz := (hf z).mp hz
  have gx := (hg x).mp hx
  have hn : ¬ Function.Injective (f.prod g) := by
    intro hin
    have hd := LinearMap.finrank_le_finrank_of_injective hin
    simp [H,Module.finrank_prod] at hd
  obtain ⟨a,b,hab,hne'⟩ := Function.not_injective_iff.mp hn
  let y := a-b
  have hy : y ≠ 0 := sub_ne_zero.mpr hne'
  have fy : f y = 0 := by rw [show y = a-b from rfl,map_sub,sub_eq_zero]; exact congrArg Prod.fst hab
  have gy : g y = 0 := by rw [show y = a-b from rfl,map_sub,sub_eq_zero]; exact congrArg Prod.snd hab
  obtain ⟨i,hi⟩ : ∃ i, y i ≠ 0 := by
    by_contra! h
    exact hy (funext h)
  let A : H k →ₗ[k] H k := LinearMap.pi ![f,LinearMap.proj i,g]
  have hs : Function.Surjective A := by
    intro v
    let u := (v 0 / f x) • x + (v 2 / g z) • z
    have fu : f u = v 0 := by simp [u,map_add,map_smul,fz,smul_eq_mul,div_mul_cancel₀ _ fx]
    have gu : g u = v 2 := by simp [u,map_add,map_smul,gx,smul_eq_mul,div_mul_cancel₀ _ gz]
    let w := u + ((v 1 - u i) / y i) • y
    refine ⟨w,?_⟩
    funext j
    fin_cases j
    · change f w = v 0
      simp [w,fu,fy]
    · change w i = v 1
      simp [w,Pi.smul_apply,smul_eq_mul,div_mul_cancel₀ _ hi]
    · change g w = v 2
      simp [w,gu,gy]
  let c := LinearEquiv.ofBijective A ⟨LinearMap.injective_iff_surjective.mpr hs,hs⟩
  exact ⟨c,Submodule.ext (fun v => (hf v).symm),Submodule.ext (fun v => (hg v).symm)⟩

theorem realize_plane (Q : Submodule k (H k)) (hq : Module.finrank k Q = 2) :
    ∃ c : AutH k, plane c 2 = Q := by
  let e := LinearEquiv.refl k (H k)
  by_cases h : plane e 0 = Q
  · obtain ⟨c,_,hc⟩ := realize_pair (plane e 2) Q (plane_dim e 2) hq
      (by rw [← h]; exact (plane_ne e).symm)
    exact ⟨c,hc⟩
  · obtain ⟨c,_,hc⟩ := realize_pair (plane e 0) Q (plane_dim e 0) hq h
    exact ⟨c,hc⟩

theorem marks_iff {T : Submodule k (Rect k u)}
    (hL : ∀ w : W k, w ≠ 0 → LineRealized (↑T : Set (Rect k u)) w) (m n : Markings T) :
    FixedIso m.val n.val ↔ MarkedEquivalent m.val n.val :=
  fixed_module_iso_iff_marked_equiv _ _ (by rw [m.property.2]; exact hL)
    (by rw [n.property.2]; exact hL)

theorem expand_normal (c : AutH k) (x : H k) (i : Fin 3) :
    c x i = x 0 * normalMatrix c i 0 + x 1 * normalMatrix c i 1
      + x 2 * normalMatrix c i 2 := linearExpansion c x i

theorem plane_entry (m n : AutH k) (i j : Fin 3) (hne : j ≠ i)
    (he : plane m i = plane n i) : normalMatrix (m.symm.trans n) i j = 0 := by
  have h : m.symm (Pi.single j 1) ∈ plane m i := by simp [Ne.symm hne]
  rw [he] at h
  exact h

#print axioms realize_pair
#print axioms realize_plane
end P029.FieldExtension
