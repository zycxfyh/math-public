/- Uncompiled: exact finite Set.ncard cycle-count consequence.
   The FC statement counts precisely the cyclic permutations below. -/
import FCAdamLocalTransport

namespace FCAdamLocal
open Equiv Equiv.Perm
variable {V : Type*} [DecidableEq V]

def triangle (u v w : V) : Perm V := swap u v * swap v w

theorem triangle_u {u v w : V} (huv : u≠v) (huw : u≠w) :
    triangle u v w u=v := by
  simp [triangle,Equiv.Perm.mul_apply,Equiv.swap_apply_def,huv,huw]

theorem triangle_v {u v w : V} (hwu : w≠u) (hwv : w≠v) :
    triangle u v w v=w := by
  simp [triangle,Equiv.Perm.mul_apply,Equiv.swap_apply_def,hwu,hwv]

theorem triangle_w {u v w : V} (hv : v≠u) (hw : w≠v) :
    triangle u v w w=u := by
  simp [triangle,Equiv.Perm.mul_apply,Equiv.swap_apply_def,hw,hv]

theorem triangle_fixed {u v w x : V} (hu : x≠u) (hv : x≠v) (hw : x≠w) :
    triangle u v w x=x := by
  simp [triangle,Equiv.Perm.mul_apply,Equiv.swap_apply_def,hu,hv,hw]

theorem triangle_cycle {u v w : V} (huv : u≠v) (hwu : w≠u) (hwv : w≠v) :
    (triangle u v w).IsCycle := by
  have h1 := triangle_u huv hwu.symm
  have h2 := triangle_v hwu hwv
  refine ⟨u,by rw [h1]; exact huv.symm,?_⟩
  intro x hx
  by_cases hu : x=u
  · subst x
    exact ⟨0,by simp⟩
  by_cases hv : x=v
  · subst x
    exact ⟨1,by simpa using h1⟩
  by_cases hw : x=w
  · subst x
    refine ⟨2,?_⟩
    rw [show (2:ℤ) = 1+1 by decide,zpow_add,zpow_one,Equiv.Perm.mul_apply,h1,h2]
  exact False.elim (hx (triangle_fixed hu hv hw))

theorem triangle_valid {A : V → V → Prop} {u v w : V}
    (huv : u≠v) (hwu : w≠u) (hwv : w≠v)
    (h1 : A u v) (h2 : A v w) (h3 : A w u) :
    triangle u v w ∈ cycles A := by
  refine ⟨triangle_cycle huv hwu hwv,?_⟩
  intro x hx
  by_cases hu : x=u
  · subst x
    rw [triangle_u huv hwu.symm]
    exact h1
  by_cases hv : x=v
  · subst x
    rw [triangle_v hwu hwv]
    exact h2
  by_cases hw : x=w
  · subst x
    rw [triangle_w huv.symm hwv]
    exact h3
  exact False.elim (hx (triangle_fixed hu hv hw))

theorem local_cycle_nonincrease [Fintype V] {A : V → V → Prop}
    {u v : V} (hne : u≠v) (huv : A u v)
    (hout : ∀ w, w≠u → w≠v → A u w → A v w)
    (hin : ∀ w, w≠u → w≠v → A w v → A w u) :
    numCycles (rev A u v) ≤ numCycles A := by
  unfold numCycles
  exact Set.ncard_le_ncard_of_injOn (move u v)
    (fun _ hp => move_valid hne huv hout hin hp) (move_injOn hne)

theorem local_cycle_strict [Fintype V] {A : V → V → Prop}
    {u v w : V} (hne : u≠v) (hwu : w≠u) (hwv : w≠v)
    (huv : A u v) (hvw : A v w) (hwuA : A w u) (hnuw : ¬ A u w)
    (hout : ∀ x, x≠u → x≠v → A u x → A v x)
    (hin : ∀ x, x≠u → x≠v → A x v → A x u) :
    numCycles (rev A u v) < numCycles A := by
  have hsub : move u v '' cycles (rev A u v) ⊆ cycles A := by
    rintro p ⟨q,hq,rfl⟩
    exact move_valid hne huv hout hin hq
  have hstrict : move u v '' cycles (rev A u v) ⊂ cycles A := by
    apply Set.ssubset_iff_subset_ne.mpr
    refine ⟨hsub,?_⟩
    intro he
    have ht := triangle_valid hne hwu hwv huv hvw hwuA
    have hmiss := omitted hne hwu hwv hnuw (triangle_u hne hwu.symm) (triangle_v hwu hwv)
    exact hmiss (he.symm ▸ ht)
  have hcard := (move_injOn (A:=A) hne).ncard_image
  unfold numCycles
  rw [← hcard]
  exact Set.ncard_lt_ncard hstrict

-- Exact FC literal Digraph adjacency predicates can be supplied by a consumer.
-- We require precisely orientation/asymmetry (no hidden path assumptions).
theorem local_oriented_reversal [Fintype V] {A : V → V → Prop}
    (hasym : ∀ x y, A x y → ¬ A y x)
    {u v w : V} (huv : A u v) (hvw : A v w) (hwu : A w u)
    (hout : ∀ x, x≠u → x≠v → A u x → A v x)
    (hin : ∀ x, x≠u → x≠v → A x v → A x u) :
    {p : Perm V | p.IsCycle ∧ ∀ x, p x≠x → rev A u v x (p x)}.ncard <
    {p : Perm V | p.IsCycle ∧ ∀ x, p x≠x → A x (p x)}.ncard := by
  have hne : u≠v := by intro h; subst v; exact hasym u u huv huv
  have hwu' : w≠u := by intro h; subst w; exact hasym u v huv hvw
  have hwv : w≠v := by intro h; subst w; exact hasym u v huv hwu
  exact local_cycle_strict hne hwu' hwv huv hvw hwu (hasym w u hwu) hout hin

end FCAdamLocal
