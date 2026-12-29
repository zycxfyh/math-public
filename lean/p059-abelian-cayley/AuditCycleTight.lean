import CayleyCycleTight
open scoped Pointwise
open Finset
namespace AbelianCayleyBound

theorem cycle_signs_distinct (q:Nat) (hq:3≤q) : (1:ZMod q)≠-1 := by
  intro H
  have H0:((2:Nat):ZMod q)=0:=by
    have E:(1:ZMod q)+1=0:=(congrArg (fun x:ZMod q=>x+1) H).trans (neg_add_cancel _)
    rw [Nat.cast_ofNat,←one_add_one_eq_two]; exact E
  have Hdiv: q∣2:=(ZMod.natCast_eq_zero_iff 2 q).mp H0
  have Hle:=Nat.le_of_dvd (by decide:0<2) Hdiv
  omega

theorem cycle_symmetric_generators (q:Nat) (hq:3≤q) :
    cycleA q∩(-cycleA q)={0} ∧ (cycleA q∪(-cycleA q)).card=3 := by
  have H1:=cycle_one_nonzero q hq
  have H2:=cycle_signs_distinct q hq
  have H3:(-(1:ZMod q))≠0:=by simpa using H1
  have Hneg: -cycleA q=({0,-1}:Finset (ZMod q)):=by
    unfold cycleA
    ext x
    simp [mem_neg]
  rw [Hneg]
  constructor
  · unfold cycleA
    ext x
    simp only [mem_inter,mem_insert,mem_singleton]
    constructor
    · rintro ⟨h|h,k|k⟩
      · exact h
      · exact h
      · exact k
      · exact False.elim (H2 (h.symm.trans k))
    · intro h
      exact ⟨Or.inl h,Or.inl h⟩
  · have E:cycleA q∪({0,-1}:Finset (ZMod q))=({0,1,-1}:Finset (ZMod q)):=by
      unfold cycleA
      ext x
      simp only [mem_union,mem_insert,mem_singleton]
      tauto
    rw [E,card_insert_of_notMem,card_insert_of_notMem,card_singleton]
    · simpa using H2
    · simp [Ne.symm H1,Ne.symm H3]

theorem cycle_tight_selected_orientation (q:Nat) (hq:3≤q) :
    ((cycleA q∪(-cycleA q)).card=3) ∧
    (∀ x y:ZMod q,(Adj (cycleA q) x y↔Arrow (cycleA q) x y∨Arrow (cycleA q) y x)∧
      ¬(Arrow (cycleA q) x y∧Arrow (cycleA q) y x)) ∧
    (∀ x y:ZMod q,∃ l≤steps q 3,Walk (cycleA q) x y l) ∧
    (∀ l,Walk (cycleA q) (0:ZMod q) (-1:ZMod q) l→steps q 3≤l) := by
  letI : NeZero q := ⟨by omega⟩
  have H:=cycle_symmetric_generators q hq
  refine ⟨H.2,arrow_orientation _ H.1,?_⟩
  rw [cycle_ratio_tight q hq]
  exact cycle_diameter_exact q hq

#check @cycle_tight_selected_orientation
#print axioms cycle_diameter_exact
#print axioms cycle_symmetric_generators
#print axioms cycle_tight_selected_orientation
end AbelianCayleyBound
