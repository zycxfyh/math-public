import LovaszBipartiteReach

namespace LovaszMin.BipartiteFlip
open Classical Relation
noncomputable section

abbrev Away {A : Type*} (u : A) := {x : A // x ≠ u}

/-- Swap the omitted element in a matching domain, reusing Equiv.swap. -/
def swapAway {A : Type*} (u v : A) (hne : u ≠ v) : Away v ≃ Away u :=
  (Equiv.swap u v).subtypeEquiv (fun x => by
    by_cases hx : x = u
    · subst x
      simp [hne, Ne.symm hne]
    by_cases hy : x = v
    · subst x
      simp
    · rw [Equiv.swap_apply_of_ne_of_ne hx hy]
      simp [hx,hy])

theorem swapAway_val {A : Type*} (u v : A) (hne : u ≠ v) (a : Away v) :
    (swapAway u v hne a).val = Equiv.swap u v a.val := rfl

def Compatible {A : Type*} (D : A → A → Prop) {r s : A}
    (e : Away s ≃ Away r) : Prop :=
  ∀ a, (e a).val = a.val ∨ D a.val (e a).val

def StableAbove {A : Type*} (rank : A → Nat) {r s : A}
    (e : Away s ≃ Away r) : Prop :=
  ∀ a, rank s < rank a.val → (e a).val = a.val

/-- Every reachability witness in a strictly ranked arc relation provides
an actual bijection of matching domains. In addition, vertices beyond the
current path endpoint in rank retain their reference partner. -/
theorem ranked_reach_matching {A : Type*} (D : A → A → Prop) (rank : A → Nat)
    (hRank : ∀ u v, D u v → rank u < rank v) {r s : A}
    (h : ReflTransGen D r s) :
    ∃ e : Away s ≃ Away r, Compatible D e ∧ StableAbove rank e := by
  induction h with
  | refl =>
    exact ⟨Equiv.refl _, fun _ => Or.inl rfl, fun _ _ => rfl⟩
  | @tail u v hu huv ih =>
    obtain ⟨e,he,hs⟩ := ih
    have hlt := hRank u v huv
    have hne : u ≠ v := fun h => (Nat.ne_of_lt hlt) (congrArg rank h)
    let f := (swapAway u v hne).trans e
    have hcomp (a : Away v) : (f a).val = a.val ∨ D a.val (f a).val := by
      by_cases ha : a.val = u
      · have hw : (swapAway u v hne a).val = v := by rw [swapAway_val,ha,Equiv.swap_apply_left]
        have hf := hs (swapAway u v hne a) (by rw [hw]; exact hlt)
        right
        change D a.val (e (swapAway u v hne a)).val
        rw [ha,hf,hw]
        exact huv
      · have hw : (swapAway u v hne a).val = a.val := by
          rw [swapAway_val, Equiv.swap_apply_of_ne_of_ne ha a.property]
        have hh := he (swapAway u v hne a)
        change (e (swapAway u v hne a)).val = a.val ∨ D a.val (e (swapAway u v hne a)).val
        rw [hw] at hh
        exact hh
    have hstable (a : Away v) (hr : rank v < rank a.val) : (f a).val = a.val := by
      have ha : a.val ≠ u := by
        intro h
        rw [h] at hr
        omega
      have hw : (swapAway u v hne a).val = a.val := by
        rw [swapAway_val, Equiv.swap_apply_of_ne_of_ne ha a.property]
      change (e (swapAway u v hne a)).val = a.val
      rw [hs _ (by rw [hw]; omega),hw]
    exact ⟨f,hcomp,hstable⟩

theorem tree_reach_matching {A : Type*} (D : A → A → Prop) (r s : A)
    (h : ReflTransGen D r s) :
    ∃ e : Away s ≃ Away r, Compatible (BipartiteReach.TreeArc D r) e := by
  obtain ⟨e,he,_⟩ := ranked_reach_matching (BipartiteReach.TreeArc D r)
    (BipartiteReach.rank D r) (fun _ _ h => BipartiteReach.tree_rank_strict h)
    ((BipartiteReach.tree_preserves_reach D r s).mp h)
  exact ⟨e,he⟩

#print axioms ranked_reach_matching
#print axioms tree_reach_matching
end
end LovaszMin.BipartiteFlip
