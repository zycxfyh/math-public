import CayleyCycleTight
import Mathlib.GroupTheory.SpecificGroups.Cyclic
open scoped Pointwise
open Finset
namespace AbelianCayleyBound
variable {G:Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]

-- Coordinates chosen on each finite cyclic coset, not a global order embedding.
noncomputable def orbitRepQ (s:G) (x:G ⧸ AddSubgroup.zmultiples s) : G :=
  Classical.choose (QuotientAddGroup.mk_surjective (s:=AddSubgroup.zmultiples s) x)
noncomputable def orbitRep (s x:G) : G := orbitRepQ s (QuotientAddGroup.mk x)
theorem orbitRep_mk (s x:G) :
    (QuotientAddGroup.mk (orbitRep s x) : G ⧸ AddSubgroup.zmultiples s)=QuotientAddGroup.mk x :=
  Classical.choose_spec (QuotientAddGroup.mk_surjective (s:=AddSubgroup.zmultiples s)
    (QuotientAddGroup.mk x))

theorem orbitRep_step (s x:G) : orbitRep s (x+s)=orbitRep s x := by
  have hs : s∈AddSubgroup.zmultiples s:=AddSubgroup.mem_zmultiples_iff.mpr ⟨1,by simp⟩
  have H:(QuotientAddGroup.mk (x+s):G ⧸ AddSubgroup.zmultiples s)=QuotientAddGroup.mk x:=
    QuotientAddGroup.eq_iff_sub_mem.mpr (by simpa using hs)
  unfold orbitRep
  rw [H]

theorem orbitInt_exists (s x:G) : ∃ z:ℤ,z•s=x-orbitRep s x := by
  apply AddSubgroup.mem_zmultiples_iff.mp
  exact QuotientAddGroup.eq_iff_sub_mem.mp (orbitRep_mk s x).symm

noncomputable def orbitInt (s x:G) : ℤ := Classical.choose (orbitInt_exists s x)

theorem orbitInt_spec (s x:G) : orbitInt s x•s=x-orbitRep s x :=
  Classical.choose_spec (orbitInt_exists s x)

noncomputable def orbitCoord (s x:G) : ZMod (addOrderOf s) := orbitInt s x

theorem orbitCoord_step (s x:G) : orbitCoord s (x+s)=orbitCoord s x+1 := by
  have H : (orbitInt s (x+s)-(orbitInt s x+1))•s=0:=by
    rw [sub_zsmul,add_zsmul,one_zsmul,orbitInt_spec,orbitInt_spec,orbitRep_step]
    abel
  have Hdiv : (addOrderOf s:ℤ)∣orbitInt s (x+s)-(orbitInt s x+1):=
    (addOrderOf_dvd_iff_zsmul_eq_zero).mpr H
  have Hcast : ((orbitInt s (x+s)-(orbitInt s x+1):ℤ):ZMod (addOrderOf s))=0:=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr Hdiv
  push_cast at Hcast
  exact sub_eq_zero.mp Hcast

-- A residue's parity alternates except at wrap q-1 -> 0 for odd q.
def residueColor {q:Nat} (a:ZMod q) : Bool := decide (a.val%2=1)

theorem residue_color_reaches (q:Nat) (hq:3≤q) (hodd:q%2=1)
    (a:ZMod q) (b:Bool) : ∃ i:Nat,i≤2 ∧ residueColor (a+(i:ZMod q))=b := by
  letI : NeZero q := ⟨by omega⟩
  letI : Fact (1<q) := ⟨by omega⟩
  by_cases h:residueColor a=b
  · exact ⟨0,by decide,by simpa using h⟩
  · have hval:a.val<q:=ZMod.val_lt a
    by_cases hnext:a.val+1<q
    · have H:(a+(1:ZMod q)).val=a.val+1:=by
        rw [ZMod.val_add,ZMod.val_one,Nat.mod_eq_of_lt hnext]
      refine ⟨1,by decide,?_⟩
      unfold residueColor at *
      rw [Nat.cast_one,H]
      cases b <;> simp_all <;> omega
    · have hlast:a.val=q-1:=by omega
      have H:(a+(2:ZMod q)).val=1:=by
        have htwo : (2:ZMod q).val=2:=by simpa using (ZMod.val_natCast (n:=q) 2).trans (Nat.mod_eq_of_lt (by omega : 2<q))
        rw [ZMod.val_add,htwo,hlast]
        have E:q-1+2=q+1:=by omega
        rw [E,Nat.add_mod,Nat.mod_self,Nat.mod_eq_of_lt (by omega:1<q)]
        simp [Nat.mod_eq_of_lt (by omega:1<q)]
      refine ⟨2,by decide,?_⟩
      unfold residueColor at *
      rw [Nat.cast_ofNat,H]
      cases b <;> simp_all <;> omega

noncomputable def rungColor (s x:G) : Bool := residueColor (orbitCoord s x)

theorem coord_nsmul (s x:G) (i:Nat) :
    orbitCoord s (x+i•s)=orbitCoord s x+(i:ZMod (addOrderOf s)) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [succ_nsmul,←add_assoc,orbitCoord_step,ih,Nat.cast_succ,add_assoc]

theorem rung_color_reaches (s:G) (hq:3≤addOrderOf s)
    (hodd:addOrderOf s%2=1) (x:G) (b:Bool) :
    ∃ i≤2,rungColor s (x+i•s)=b := by
  obtain ⟨i,hi,hc⟩:=residue_color_reaches (addOrderOf s) hq hodd (orbitCoord s x) b
  exact ⟨i,hi,by simpa [rungColor,coord_nsmul] using hc⟩

#print axioms orbitCoord_step
#print axioms residue_color_reaches
#print axioms rung_color_reaches
end AbelianCayleyBound
