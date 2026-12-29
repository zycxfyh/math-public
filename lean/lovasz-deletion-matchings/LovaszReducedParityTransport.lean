/- UNCOMPILED candidate. Transport ordered Fin interval cardinalities
to the Nat arithmetic proof and consume the abstract mate descent. -/
import LovaszIntervalParity
import LovaszReducedIntervalMate

namespace LovaszMin.ReducedIntervalMate
open Classical
noncomputable section

theorem image_interval {n : Nat} (s i j : Fin n) (p : Nat→Prop) :
    (Finset.univ.filter (fun x : Fin n => x≠s ∧ inside i j x ∧ p x.val)).image Fin.val =
      ((Finset.Ioo i.val j.val).filter p).erase s.val := by
  ext x
  constructor
  · intro hx
    obtain ⟨v,hv,hvx⟩ := Finset.mem_image.mp hx
    obtain ⟨hs,hi,hp⟩ := (Finset.mem_filter.mp hv).2
    subst x
    exact Finset.mem_erase.mpr ⟨fun he=>hs (Fin.ext he),
      Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr hi,hp⟩⟩
  · intro hx
    obtain ⟨hs,hx'⟩ := Finset.mem_erase.mp hx
    obtain ⟨hi,hp⟩ := Finset.mem_filter.mp hx'
    have hi' := Finset.mem_Ioo.mp hi
    let v : Fin n := ⟨x,hi'.2.trans j.isLt⟩
    exact Finset.mem_image.mpr ⟨v,Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      fun he=>hs (congrArg Fin.val he),hi',hp⟩,rfl⟩

theorem interval_card_same {n : Nat} (s i j : Fin n) :
    (same s i j).card = ((IntervalParity.same i.val j.val).erase s.val).card := by
  calc
    _ = ((same s i j).image Fin.val).card := (Finset.card_image_of_injective _ Fin.val_injective).symm
    _ = _ := by
      apply congrArg Finset.card
      unfold same IntervalParity.same parity
      convert image_interval s i j (fun x=>x%2=i.val%2) using 4 <;> apply Subsingleton.elim

theorem interval_card_opposite {n : Nat} (s i j : Fin n) :
    (opposite s i j).card = ((IntervalParity.opp i.val j.val).erase s.val).card := by
  calc
    _ = ((opposite s i j).image Fin.val).card := (Finset.card_image_of_injective _ Fin.val_injective).symm
    _ = _ := by
      apply congrArg Finset.card
      unfold opposite IntervalParity.opp parity
      convert image_interval s i j (fun x=>x%2≠i.val%2) using 4 <;> apply Subsingleton.elim

theorem every_chord_spans {n : Nat} {s : Fin n} (M : ReducedMate n s) :
    ∀ i j,chord M i j→inside i j s := by
  apply no_nonspanning_of_surplus M
  intro i j hc hno
  have h := IntervalParity.surplus_erase_outside hc.2.1 hc.2.2.2 hno
  rw [interval_card_same,interval_card_opposite]
  omega

theorem shortest_chord_even_if_odd {n : Nat} {s : Fin n} (M : ReducedMate n s)
    (hs : parity s=1) {i j : Fin n} (hc : chord M i j)
    (hmin : ∀ a b,chord M a b→j.val-i.val≤b.val-a.val) : parity i=0 := by
  have h := shortest_opposite M (by
    intro a b hab hspan he
    have hh := IntervalParity.surplus_erase_same hab.2.1 hab.2.2.2 hspan.1 hspan.2 he.symm
    rw [interval_card_same,interval_card_opposite]
    omega) hc (every_chord_spans M i j hc) hmin
  have hp : parity i<2 := Nat.mod_lt _ (by decide)
  omega

end
end LovaszMin.ReducedIntervalMate