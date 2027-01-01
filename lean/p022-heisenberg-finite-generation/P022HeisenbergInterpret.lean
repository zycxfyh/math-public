import P022HeisenbergCore
namespace P022.Heisenberg
variable {K : Type*} [Field K]

/-- The exact Mal'cev multiplication graph, with pair u,v as parameters. -/
def ProductGraph (u v z w t : Heisenberg K) : Prop :=
  ∃ x y : Heisenberg K, comm x u=1 ∧ comm y v=1 ∧
    comm x v=z ∧ comm u y=w ∧ comm x y=t

theorem det_coordinates (x u v : Heisenberg K) (α : K) (hd : det u v≠0)
    (hxu : det x u=0) (hxv : det x v=α*det u v) :
    x.a=α*u.a ∧ x.b=α*u.b := by
  have h1 : (x.a-α*u.a)*det u v=0 := by
    unfold det at *
    linear_combination u.a * hxv - v.a * hxu
  have h2 : (x.b-α*u.b)*det u v=0 := by
    unfold det at *
    linear_combination u.b * hxv - v.b * hxu
  exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right hd),
    sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_right hd)⟩

theorem delta_noncommuting (u v : Heisenberg K) : comm u v≠1 ↔ det u v≠0 := by
  rw [comm_formula,← central_zero]
  exact central_injective.ne_iff

theorem scaled_central_add (u v : Heisenberg K) (α β γ : K)
    (hd : det u v≠0) :
    central (α*det u v)*central (β*det u v)=central (γ*det u v) ↔ α+β=γ := by
  rw [← central_add]
  constructor
  · intro h
    have h' := central_injective h
    rw [← add_mul] at h'
    exact mul_right_cancel₀ hd h'
  · intro h
    rw [← h,add_mul]

/-- Exact first-order multiplication relation on the central coordinate copy
of K, for every noncommuting parameter pair, not just the standard basis. -/
theorem scaled_central_product (u v : Heisenberg K) (α β γ : K)
    (hd : det u v≠0) :
    ProductGraph u v (central (α*det u v)) (central (β*det u v))
      (central (γ*det u v)) ↔ α*β=γ := by
  constructor
  · rintro ⟨x,y,hxu,hyv,hxv,huy,hxy⟩
    have hxu' : det x u=0 := central_injective ((comm_formula x u).symm.trans (hxu.trans central_zero.symm))
    have hyv' : det y v=0 := central_injective ((comm_formula y v).symm.trans (hyv.trans central_zero.symm))
    have hxv' : det x v=α*det u v := central_injective ((comm_formula x v).symm.trans hxv)
    have huy' : det u y=β*det u v := central_injective ((comm_formula u y).symm.trans huy)
    have hd' : det v u≠0 := by
      intro h
      apply hd
      unfold det at *
      linear_combination -h
    have hyu' : det y u=β*det v u := by
      unfold det at *
      linear_combination -huy'
    obtain ⟨ha,hb⟩ := det_coordinates x u v α hd hxu' hxv'
    obtain ⟨hc,he⟩ := det_coordinates y v u β hd' hyv' hyu'
    have hxy' := central_injective ((comm_formula x y).symm.trans hxy)
    have hp : det x y=(α*β)*det u v := by simp [det,ha,hb,hc,he]; ring
    rw [hp] at hxy'
    exact mul_right_cancel₀ hd hxy'
  · intro h
    refine ⟨⟨α*u.a,α*u.b,0⟩,⟨β*v.a,β*v.b,0⟩,?_,?_,?_,?_,?_⟩
    · rw [comm_formula,← central_zero]; congr 1; simp [det]; ring
    · rw [comm_formula,← central_zero]; congr 1; simp [det]; ring
    · rw [comm_formula]; congr 1; simp [det]; ring
    · rw [comm_formula]; congr 1; simp [det]; ring
    · rw [comm_formula,← h]; congr 1; simp [det]; ring

#print axioms center_coordinates
#print axioms class_two
#print axioms scaled_central_add
#print axioms scaled_central_product
end P022.Heisenberg

