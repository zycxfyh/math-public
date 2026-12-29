import WildRamseyUniversalStrip

namespace WildRamseyUniversalRoles
open Classical WildRamseyPacking WildRamseyRootedStrip WildRamseyOrderedBlocks
open WildRamseyUniversalStrip
noncomputable section
variable {Z X : Type*} [Fintype Z] [DecidableEq Z] [Fintype X] [DecidableEq X]

/-- Any two universal roles of H are true twins. Their transposition
preserves adjacency, including when the two roles coincide. -/
theorem universal_swap (H : SimpleGraph Z) (r u : Z)
    (hr : Universal H r) (hu : Universal H u) :
    ∀x y,H.Adj x y→H.Adj (Equiv.swap r u x) (Equiv.swap r u y) := by
  intro x y hxy
  have hn : Equiv.swap r u x≠Equiv.swap r u y :=
    fun h=>H.ne_of_adj hxy ((Equiv.swap r u).injective h)
  by_cases hx:x=r
  · subst x
    have h : Equiv.swap r u y≠u := by simpa using hn.symm
    simpa using hu _ h
  by_cases hx':x=u
  · subst x
    have h : Equiv.swap r u y≠r := by simpa using hn.symm
    simpa using hr _ h
  by_cases hy:y=r
  · subst y
    have h : Equiv.swap r u x≠u := by simpa using hn
    simpa using (hu _ h).symm
  by_cases hy':y=u
  · subst y
    have h : Equiv.swap r u x≠r := by simpa using hn
    simpa using (hr _ h).symm
  simpa only [Equiv.swap_apply_of_ne_of_ne hx hx',Equiv.swap_apply_of_ne_of_ne hy hy'] using hxy

theorem universal_supported (H : SimpleGraph Z) (G : SimpleGraph X)
    (out : X→Finset X) (e : Z→X) (hei : Function.Injective e)
    (hea : ∀a b,H.Adj a b→(survive G out).Adj (e a) (e b))
    (r : Z) (hr : Universal H r) : e r∈supportH H G out := by
  exact mem_supportH.mpr ⟨(Finset.univ.image e).erase (e r),
    mem_familyH.mpr ⟨e,r,hei,hea,hr,rfl,rfl⟩⟩

/-- Richness supplies a fresh actual copy, with whichever universal role the
target block uses. Every other image point avoids the forbidden set. -/
theorem fresh_copy (H : SimpleGraph Z) (G : SimpleGraph X) (out : X→Finset X)
    (s : ℕ) (v : X) (hrich : RichH H G out s v)
    (r : Z) (hr : Universal H r) (B : Finset X) (hB : B.card<s) :
    ∃ e : Z→X,Function.Injective e ∧
      (∀a b,H.Adj a b→(survive G out).Adj (e a) (e b)) ∧ e r=v ∧
      (∀a,a≠r→e a∉B) := by
  obtain ⟨P,hP,hd,hcard⟩ := hrich
  obtain ⟨A,hA,hdis⟩ := pack_has_disjoint P B hd (hB.trans_le hcard)
  obtain ⟨e,u,hei,hea,hu,hev,hAe⟩ := mem_familyH.mp (hP hA)
  let e' : Z→X := e∘Equiv.swap r u
  have hfi : Function.Injective e' := hei.comp (Equiv.swap r u).injective
  have hroot : e' r=v := by simpa [e'] using hev
  refine ⟨e',hfi,fun a b hab=>hea _ _ (universal_swap H r u hr hu a b hab),hroot,?_⟩
  intro a ha hb
  have hne : e' a≠v := fun h=>ha (hfi (h.trans hroot.symm))
  have him : e' a∈Finset.univ.image e := Finset.mem_image.mpr ⟨Equiv.swap r u a,Finset.mem_univ _,rfl⟩
  have hAa : e' a∈A := by rw [hAe];exact Finset.mem_erase.mpr ⟨hne,him⟩
  exact (Finset.disjoint_left.mp hdis) hAa hb

#print axioms universal_swap
#print axioms universal_supported
#print axioms fresh_copy
end
end WildRamseyUniversalRoles
