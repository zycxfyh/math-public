import LovaszFourSevenThreeRoots
import LovaszBasisInverse

namespace LovaszMin.FourPendantPair
open Classical BasisCatalog
noncomputable section

/-- Both actual retained domains differ by exactly one prescribed matched pair.
This is purely a proof helper for the original matching predicates. -/
structure CutPair {N : Nat} (g : Graph N) (u v p : Fin N)
    (q : CutV u v) (a b : Fin N) : Prop where
  ab : a≠b
  edge : g.adj a b=true
  rest : ∀ x : Fin N,x≠p ↔ x=a ∨ x=b ∨ ∃ w : CutV u v,w.val=x ∧ w≠q
  separated : ∀ w : CutV u v,w≠q → w.val≠a ∧ w.val≠b
  forced : ∀ m,Matching g (some p) m → m a=b

theorem native_cut_pair_equiv {N : Nat} {g : Graph N} {u v p a b : Fin N}
    {q : CutV u v} (S : CutPair g u v p q a b) :
    Perfect g (some p) ↔ NativePerfect (cutGraph g u v) {q} := by
  constructor
  · rintro ⟨m,hm⟩
    have hma := S.forced m hm
    have hmb := mate_symm hm S.ab hma
    have hi := mate_involution hm
    have retained (x : CutV u v) (hx : x≠q) : x.val≠p :=
      (S.rest _).mpr (Or.inr (Or.inr ⟨x,rfl,hx⟩))
    have image (x : CutV u v) (hx : x≠q) :
        ∃ y : CutV u v,y.val=m x.val ∧ y≠q := by
      have hxp : some p≠some x.val := fun he=>retained x hx (Option.some.inj he).symm
      have hmp : m x.val≠p := fun he=>(hm.2 _ hxp).1 (congrArg some he.symm)
      rcases (S.rest _).mp hmp with he|he|he
      · have h := congrArg m he
        rw [hi,hma] at h
        exact False.elim ((S.separated x hx).2 h)
      · have h := congrArg m he
        rw [hi,hmb] at h
        exact False.elim ((S.separated x hx).1 h)
      · exact he
    let R : CutV u v→CutV u v→Prop := fun x y=>x≠q ∧ y≠q ∧ m x.val=y.val
    refine ⟨R,⟨?_,?_,?_⟩⟩
    · intro x y h
      exact ⟨h.2.1,h.1,by rw [←h.2.2,hi]⟩
    · intro x y h
      have hd : some p≠some x.val := fun he=>retained x h.1 (Option.some.inj he).symm
      refine ⟨by simpa using h.1,by simpa using h.2.1,?_⟩
      change g.adj x.val y.val=true
      rw [←h.2.2]
      exact (hm.2 _ hd).2.2
    · intro x hx
      have hx' : x≠q := by simpa using hx
      obtain ⟨y,hy,hy'⟩ := image x hx'
      exact ⟨y,⟨hx',hy',hy.symm⟩,fun w hw=>Subtype.ext (hw.2.2.symm.trans hy.symm)⟩
  · rintro ⟨R,hR⟩
    let H : Fin N→Fin N→Prop := fun x y=>
      (x=a∧y=b)∨(x=b∧y=a)∨
      ∃ x' y' : CutV u v,x'.val=x ∧ y'.val=y ∧ R x' y'
    have ra : a≠p := (S.rest a).mpr (Or.inl rfl)
    have rb : b≠p := (S.rest b).mpr (Or.inr (Or.inl rfl))
    have ret (x : CutV u v) (hx : x∉({q}:Finset (CutV u v))) : x.val≠p :=
      (S.rest x.val).mpr (Or.inr (Or.inr ⟨x,rfl,by simpa using hx⟩))
    have hn : NativePairing (decode g) {p} H := by
      refine ⟨?_,?_,?_⟩
      · intro x y h
        rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨x',y',hx,hy,h⟩
        · exact Or.inr (Or.inl ⟨rfl,rfl⟩)
        · exact Or.inl ⟨rfl,rfl⟩
        · exact Or.inr (Or.inr ⟨y',x',hy,hx,hR.1 _ _ h⟩)
      · intro x y h
        rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨x',y',rfl,rfl,h⟩
        · exact ⟨by simpa using ra,by simpa using rb,S.edge⟩
        · exact ⟨by simpa using rb,by simpa using ra,adj_symm S.edge⟩
        · exact ⟨by simpa using ret x' (hR.2.1 _ _ h).1,
            by simpa using ret y' (hR.2.1 _ _ h).2.1,(hR.2.1 _ _ h).2.2⟩
      · intro x hx
        have hx' : x≠p := by simpa using hx
        rcases (S.rest x).mp hx' with he|he|⟨x',hxe,hxq⟩
        · subst x
          refine ⟨b,Or.inl ⟨rfl,rfl⟩,?_⟩
          intro w hw
          rcases hw with ⟨_,h⟩|⟨h,_⟩|⟨x',y',hx,hy,h⟩
          · exact h
          · exact False.elim (S.ab h)
          · have hxq : x'≠q := by simpa using (hR.2.1 _ _ h).1
            exact False.elim ((S.separated x' hxq).1 hx)
        · subst x
          refine ⟨a,Or.inr (Or.inl ⟨rfl,rfl⟩),?_⟩
          intro w hw
          rcases hw with ⟨h,_⟩|⟨_,h⟩|⟨x',y',hx,hy,h⟩
          · exact False.elim (S.ab h.symm)
          · exact h
          · have hxq : x'≠q := by simpa using (hR.2.1 _ _ h).1
            exact False.elim ((S.separated x' hxq).2 hx)
        · subst x
          obtain ⟨y',hxy,huniq⟩ := hR.2.2 x' (by simpa using hxq)
          refine ⟨y'.val,Or.inr (Or.inr ⟨x',y',rfl,rfl,hxy⟩),?_⟩
          intro w hw
          rcases hw with ⟨h,_⟩|⟨h,_⟩|⟨z',t',hz,ht,h⟩
          · exact False.elim ((S.separated x' hxq).1 h)
          · exact False.elim ((S.separated x' hxq).2 h)
          · have he : z'=x' := Subtype.ext hz
            subst z'
            exact ht.symm.trans (congrArg Subtype.val (huniq _ h))
    have hp := (pairing_transport (Equiv.refl (Fin N)) (decode g) {p}
      (some p) (by intro x; simp [eq_comm])).mp ⟨H,hn⟩
    simpa [encode_decode] using hp

#print axioms native_cut_pair_equiv
end
end LovaszMin.FourPendantPair
