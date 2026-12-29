import AuditCayley
open scoped Pointwise
open Finset
namespace AbelianCayleyBound

def cycleA (q:Nat) : Finset (ZMod q) := {0,1}

theorem cycle_one_nonzero (q:Nat) (hq:3≤q) : (1:ZMod q)≠0 := by
  intro H
  have Hdiv:q∣1:=(ZMod.natCast_eq_zero_iff 1 q).mp (by simpa using H)
  have Hle:=Nat.le_of_dvd (by decide :0<1) Hdiv
  omega

theorem cycle_arrow (q:Nat) (hq:3≤q) (x y:ZMod q) :
    Arrow (cycleA q) x y ↔ y=x+1 := by
  constructor
  · rintro ⟨hm,hn⟩
    have H:y-x=1:=by
      rcases mem_insert.mp hm with H|H
      · exact False.elim (hn (sub_eq_zero.mp H))
      · exact mem_singleton.mp H
    calc y=(y-x)+x:=by abel
      _=x+1:=by rw [H,add_comm]
  · intro H
    refine ⟨?_ ,?_⟩
    · change y-x∈({0,1}:Finset (ZMod q))
      rw [H,show x+1-x=1 by abel]
      simp
    · intro E
      exact cycle_one_nonzero q hq (add_left_cancel (H.symm.trans (E.trans (add_zero _).symm)))

theorem cycle_walk_displacement (q:Nat) (hq:3≤q) {x y:ZMod q} {l:Nat}
    (H:Walk (cycleA q) x y l) : y=x+(l:ZMod q) := by
  induction H with
  | nil => simp
  | @snoc y z l hw ha ih =>
    rw [(cycle_arrow q hq _ _).mp ha,ih,Nat.cast_add,Nat.cast_one,add_assoc]

theorem cycle_walk_construct (q:Nat) (hq:3≤q) (x:ZMod q) (l:Nat) :
    Walk (cycleA q) x (x+(l:ZMod q)) l := by
  induction l with
  | zero => simpa using Walk.nil (A:=cycleA q) x
  | succ l ih =>
    have H:Arrow (cycleA q) (x+(l:ZMod q)) (x+(l+1:Nat)) :=
      (cycle_arrow q hq _ _).mpr (by push_cast; ring)
    exact Walk.snoc ih H

theorem cycle_diameter_exact (q:Nat) (hq:3≤q) :
    (∀ x y:ZMod q,∃ l≤q-1,Walk (cycleA q) x y l) ∧
    (∀ l,Walk (cycleA q) (0:ZMod q) (-1:ZMod q) l→q-1≤l) := by
  letI : NeZero q := ⟨by omega⟩
  constructor
  · intro x y
    let l:=(y-x).val
    have hlt:l<q:=ZMod.val_lt _
    have hw:=cycle_walk_construct q hq x l
    have H:x+(l:ZMod q)=y:=by
      dsimp [l]
      rw [ZMod.natCast_zmod_val]
      abel
    exact ⟨l,by omega,H▸hw⟩
  · intro l hw
    have H:=cycle_walk_displacement q hq hw
    have H0:((l+1:Nat):ZMod q)=0:=by
      rw [Nat.cast_add,Nat.cast_one]
      have H1:(l:ZMod q)=-1:=by simpa using H.symm
      rw [H1]
      simp
    have Hdiv:= (ZMod.natCast_eq_zero_iff (l+1) q).mp H0
    have Hle:=Nat.le_of_dvd (by omega :0<l+1) Hdiv
    omega

theorem cycle_ratio_tight (q:Nat) (hq:3≤q) : steps q 3=q-1:=by
  unfold steps
  omega

#check @cycle_diameter_exact
#print axioms cycle_arrow
#print axioms cycle_walk_displacement
#print axioms cycle_walk_construct
#print axioms cycle_diameter_exact
#print axioms cycle_ratio_tight
end AbelianCayleyBound
