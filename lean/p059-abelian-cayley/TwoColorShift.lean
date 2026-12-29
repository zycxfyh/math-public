import RungColor
namespace AbelianCayleyBound

-- A sharper witnessed first request: if two steps are needed, land exactly at residue 1.
theorem first_color_special (q:Nat) (hq:3≤q) (ho:q%2=1) (a:ZMod q) (b:Bool) :
    ∃ i:Nat,i≤2 ∧ residueColor (a+(i:ZMod q))=b ∧
      (i≤1 ∨ (a+(i:ZMod q)).val=1) := by
  letI : NeZero q := ⟨by omega⟩
  letI : Fact (1<q) := ⟨by omega⟩
  by_cases h:residueColor a=b
  · exact ⟨0,by decide,by simpa using h,Or.inl (by decide)⟩
  have hval:a.val<q:=ZMod.val_lt a
  by_cases hnext:a.val+1<q
  · have H:(a+(1:ZMod q)).val=a.val+1:=by
      rw [ZMod.val_add,ZMod.val_one,Nat.mod_eq_of_lt hnext]
    refine ⟨1,by decide,?_,Or.inl (by decide)⟩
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
    refine ⟨2,by decide,?_,Or.inr (by simpa using H)⟩
    unfold residueColor at *
    rw [Nat.cast_ofNat,H]
    cases b <;> simp_all <;> omega

-- The second request need not be opposite; both colors are allowed.
theorem two_color_requests (q:Nat) (hq:3≤q) (ho:q%2=1) (a:ZMod q) (b c:Bool) :
    ∃ i j:Nat,i+j≤3 ∧ residueColor (a+(i:ZMod q))=b ∧
      residueColor ((a+(i:ZMod q))+(j:ZMod q))=c := by
  letI : NeZero q := ⟨by omega⟩
  letI : Fact (1<q) := ⟨by omega⟩
  obtain ⟨i,hi,hb,hcase⟩:=first_color_special q hq ho a b
  rcases hcase with hsmall|hspecial
  · obtain ⟨j,hj,hc⟩:=residue_color_reaches q hq ho (a+(i:ZMod q)) c
    exact ⟨i,j,by omega,hb,hc⟩
  · cases c
    · have H:((a+(i:ZMod q))+(1:ZMod q)).val=2:=by
        rw [ZMod.val_add,hspecial,ZMod.val_one]
        exact Nat.mod_eq_of_lt (by omega)
      refine ⟨i,1,by omega,hb,?_⟩
      unfold residueColor
      rw [Nat.cast_one,H]
      decide
    · refine ⟨i,0,by omega,hb,?_⟩
      simp only [Nat.cast_zero,add_zero,residueColor,hspecial]
      decide

variable {G:Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
theorem two_rung_requests (s x:G) (hq:3≤addOrderOf s) (ho:addOrderOf s%2=1) (b c:Bool) :
    ∃ i j:Nat,i+j≤3 ∧ rungColor s (x+i•s)=b ∧ rungColor s ((x+i•s)+j•s)=c := by
  obtain ⟨i,j,hij,hb,hc⟩:=two_color_requests (addOrderOf s) hq ho (orbitCoord s x) b c
  exact ⟨i,j,hij,by simpa [rungColor,coord_nsmul] using hb,by simpa [rungColor,coord_nsmul] using hc⟩

example : residueColor (2:ZMod 3)=false ∧ residueColor ((2:ZMod 3)+1)=false ∧
    residueColor ((2:ZMod 3)+2)=true ∧ residueColor ((2:ZMod 3)+3)=false := by decide

#print axioms first_color_special
#print axioms two_color_requests
#print axioms two_rung_requests
end AbelianCayleyBound