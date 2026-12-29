import LovaszBoundaryComponents

namespace LovaszMin.BoundaryComponents
open Classical
noncomputable section
variable {n : Nat} (p q : Fin n→Fin n)
    (hp : Function.Involutive p) (hq : Function.Involutive q)
local notation "H" => unionGraph p q hp hq
include hp hq

def Active (p q : Fin n→Fin n) (x : Fin n) : Prop :=
  Boundary p q x ∧ ¬(p x=x ∧ q x=x)

theorem union_comm :
    unionGraph p q hp hq=unionGraph q p hq hp := by
  ext x y
  change (x≠y ∧ (p x=y ∨ q x=y)) ↔ x≠y ∧ (q x=y ∨ p x=y)
  tauto

omit hp hq in
theorem boundary_comm (x : Fin n) : Boundary p q x ↔ Boundary q p x := by
  unfold Boundary
  tauto

theorem exactly_two_active (x : Fin n) (hx : Active p q x) :
    ∃! y, y≠x ∧ Boundary p q y ∧ (H).Reachable x y := by
  obtain ⟨hb,hn⟩ := hx
  rcases hb with hb|hb
  · exact exactly_two_boundaries p q hp hq x hb (fun he=>hn ⟨hb,he⟩)
  · have he := exactly_two_boundaries q p hq hp x hb (fun he=>hn ⟨he,hb⟩)
    rw [←union_comm p q hp hq] at he
    obtain ⟨y,hy,hyu⟩ := he
    refine ⟨y,⟨hy.1,(boundary_comm p q y).mpr hy.2.1,hy.2.2⟩,?_⟩
    intro z hz
    exact hyu z ⟨hz.1,(boundary_comm p q z).mp hz.2.1,hz.2.2⟩

/-- Vertices fixed by both involutions are isolated; a second boundary
of a nontrivial component must itself be active. -/
theorem reached_boundary_active {x y : Fin n} (hne:x≠y)
    (hy:Boundary p q y) (hr:(H).Reachable x y) : Active p q y := by
  refine ⟨hy,?_⟩
  rintro ⟨hpy,hqy⟩
  obtain ⟨w,hw⟩ := hr.symm.exists_isPath
  have hlen : 0<w.length := by
    by_contra hn
    have he:=w.getVert_length
    rw [show w.length=0 by omega,w.getVert_zero] at he
    exact hne he.symm
  have h := w.adj_getVert_succ hlen
  rw [w.getVert_zero] at h
  exact h.2.elim (fun he=>h.1 (hpy.symm.trans he))
    (fun he=>h.1 (hqy.symm.trans he))

noncomputable def endpointMate (x : Fin n) : Fin n :=
  if hx:Active p q x then Classical.choose ((exactly_two_active p q hp hq x hx).exists) else x

theorem endpointMate_spec (x : Fin n) (hx : Active p q x) :
    endpointMate p q hp hq x≠x ∧ Boundary p q (endpointMate p q hp hq x) ∧
      (H).Reachable x (endpointMate p q hp hq x) := by
  rw [endpointMate,dif_pos hx]
  exact Classical.choose_spec ((exactly_two_active p q hp hq x hx).exists)

theorem endpointMate_active (x : Fin n) (hx:Active p q x) :
    Active p q (endpointMate p q hp hq x) := by
  obtain ⟨he,hb,hr⟩:=endpointMate_spec p q hp hq x hx
  exact reached_boundary_active p q hp hq he.symm hb hr

theorem endpointMate_involutive : Function.Involutive (endpointMate p q hp hq) := by
  intro x
  by_cases hx:Active p q x
  · let y:=endpointMate p q hp hq x
    obtain ⟨hne,hy,hr⟩:=endpointMate_spec p q hp hq x hx
    have hact : Active p q y := endpointMate_active p q hp hq x hx
    have hx' : x≠y ∧ Boundary p q x ∧ (H).Reachable y x := ⟨hne.symm,hx.1,hr.symm⟩
    exact (exactly_two_active p q hp hq y hact).unique
      (endpointMate_spec p q hp hq y hact) hx'
  · simp [endpointMate,hx]

theorem endpointMate_fixed (x : Fin n) : endpointMate p q hp hq x=x ↔ ¬Active p q x := by
  constructor
  · intro he hx
    exact (endpointMate_spec p q hp hq x hx).1 he
  · intro h
    simp [endpointMate,h]

theorem endpointMate_unique (x y : Fin n) (hx:Active p q x)
    (hne:y≠x) (hy:Boundary p q y) (hr:(H).Reachable x y) :
    y=endpointMate p q hp hq x :=
  (exactly_two_active p q hp hq x hx).unique ⟨hne,hy,hr⟩ (endpointMate_spec p q hp hq x hx)

#print axioms endpointMate_spec
#print axioms endpointMate_involutive
#print axioms endpointMate_fixed
#print axioms endpointMate_unique

end
end LovaszMin.BoundaryComponents
