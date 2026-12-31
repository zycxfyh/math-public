import FCDeVosDefinitions

namespace FCDeVos

-- Closed upper masks for monochromatic reach; proof does not bound path length.
def reach (v : V) (c : C) : Nat :=
  match v.val,c.val with
  | 0,0 => 19
  | 0,1 => 1
  | 0,2 => 13
  | 0,3 => 1
  | 1,0 => 18
  | 1,1 => 42
  | 1,2 => 2
  | 1,3 => 6
  | 2,0 => 36
  | 2,1 => 21
  | 2,2 => 12
  | 2,3 => 4
  | 3,0 => 27
  | 3,1 => 40
  | 3,2 => 8
  | 3,3 => 8
  | 4,0 => 16
  | 4,1 => 17
  | 4,2 => 16
  | 4,3 => 54
  | 5,0 => 32
  | 5,1 => 32
  | 5,2 => 45
  | _ ,_ => 38

theorem reach_self : ∀ (v : V) (i : C), (reach v i).testBit v.val = true := by
  decide +kernel

theorem reach_misses_pred : ∀ (v : V) (i : C),
    (reach v i).testBit (v-1).val = false := by
  decide +kernel

theorem reach_closed : ∀ (v : V) (i : C) (a b : V),
    (reach v i).testBit a.val = true → G.Adj a b → col a b = i →
      (reach v i).testBit b.val = true := by
  unfold col
  decide +kernel

theorem reach_mask_sound (v : V) (i : C) (w : V)
    (h : Relation.ReflTransGen (fun a b ↦ G.Adj a b ∧ col a b = i) v w) :
    (reach v i).testBit w.val = true := by
  induction h with
  | refl => exact reach_self v i
  | tail _ hab ih => exact reach_closed v i _ _ ih hab.1 hab.2

theorem not_monoReachable_pred (v : V) : ¬ MonoReachable G col v (v-1) := by
  rintro ⟨i,h⟩
  have ht := reach_mask_sound v i _ h
  rw [reach_misses_pred v i] at ht
  cases ht

theorem no_monosource : ¬ ∃ v : V, ∀ w : V, MonoReachable G col v w := by
  rintro ⟨v,h⟩
  exact not_monoReachable_pred v (h (v-1))

end FCDeVos
