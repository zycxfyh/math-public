import WildRamseyUniversalRoles

namespace WildRamseyUniversalAmalgam
open Classical WildRamseyOrderedBlocks WildRamseyRootedStrip
open WildRamseyUniversalStrip WildRamseyUniversalRoles
noncomputable section
variable {Z Y X : Type*} [Fintype Z] [DecidableEq Z] [Fintype Y] [DecidableEq Y]
  [Fintype X] [DecidableEq X]

def imageAll (e : Z→Y) : Finset Y := Finset.univ.image e
def roleSet (H : SimpleGraph Z) (e : Z→Y) : Finset Y :=
  (Finset.univ.filter (Universal H)).image e
def extras (e : Z→Y) (r : Z) : Finset Y := (imageAll e).erase (e r)

def Block (H : SimpleGraph Z) (G : SimpleGraph Y) (e : Z→Y) : Prop :=
  Function.Injective e ∧ ∀a b,G.Adj (e a) (e b)↔H.Adj a b

/-- S is the actual current vertex set; U records precisely universal
roles of copies already attached. Only one previous point is shared.
There are no additional cross edges of the target G. -/
inductive Amalgam (H : SimpleGraph Z) (G : SimpleGraph Y) : Finset Y→Finset Y→Prop
  | base (e : Z→Y) : Block H G e → Amalgam H G (imageAll e) (roleSet H e)
  | attach {S U : Finset Y} (e : Z→Y) (r : Z) :
      Amalgam H G S U → Block H G e → Universal H r → e r∈U →
      Disjoint S (extras e r) →
      (∀x∈S,∀y∈extras e r,G.Adj x y→x=e r) →
      Amalgam H G (S∪extras e r) (U∪roleSet H e)

theorem roles_subset (H : SimpleGraph Z) (e : Z→Y) : roleSet H e⊆imageAll e := by
  intro y hy
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hy
  exact Finset.mem_image.mpr ⟨a,Finset.mem_univ _,rfl⟩

theorem role_inclusion (H : SimpleGraph Z) (G : SimpleGraph Y) {S U : Finset Y}
    (h : Amalgam H G S U) : U⊆S := by
  induction h with
  | base e hb => exact roles_subset H e
  | @attach S U e r hp hbl hr hroot hd hx ih =>
    intro y hy
    rcases Finset.mem_union.mp hy with hy|hy
    · exact Finset.mem_union.mpr (Or.inl (ih hy))
    · by_cases he:y=e r
      · exact Finset.mem_union.mpr (Or.inl (he.symm ▸ ih hroot))
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_erase.mpr ⟨he,roles_subset H e hy⟩))

theorem extras_card (e : Z→Y) (r : Z) (hi : Function.Injective e) :
    (extras e r).card=Fintype.card Z-1 := by
  have hroot : e r∈imageAll e := Finset.mem_image.mpr ⟨r,Finset.mem_univ _,rfl⟩
  unfold extras imageAll at *
  rw [Finset.card_erase_of_mem hroot,Finset.card_image_of_injective _ hi,Finset.card_univ]

theorem extras_mem {e : Z→Y} {r a : Z} (hi : Function.Injective e) (ha : a≠r) :
    e a∈extras e r := Finset.mem_erase.mpr ⟨fun h=>ha (hi h),
      Finset.mem_image.mpr ⟨a,Finset.mem_univ _,rfl⟩⟩

theorem extras_preimage {e : Z→Y} {r : Z} {y : Y} (hy : y∈extras e r) :
    ∃a : Z,a≠r∧e a=y := by
  obtain ⟨hn,hi⟩ := Finset.mem_erase.mp hy
  obtain ⟨a,_,hea⟩ := Finset.mem_image.mp hi
  exact ⟨a,fun h=>hn (hea.symm.trans (congrArg e h)),hea⟩

theorem seed_copy (H : SimpleGraph Z) (G : SimpleGraph Y) {S U : Finset Y}
    (h : Amalgam H G S U) : Embeds H G := by
  induction h with
  | base e hb => exact ⟨e,hb.1,fun a b hab=>(hb.2 a b).mpr hab⟩
  | attach => assumption

def GoodAmalgam (H : SimpleGraph Z) (G : SimpleGraph Y) (F : SimpleGraph X)
    (out : X→Finset X) (S U : Finset Y) (f : Y→X) : Prop :=
  (∀x∈S,∀y∈S,f x=f y→x=y) ∧
  (∀x∈U,f x∈supportH H F out) ∧
  (∀x∈S,∀y∈S,G.Adj x y→(survive F out).Adj (f x) (f y))

/-- Actual extension uses a fresh rooted H-copy and charges only previously
used vertices other than its shared root. The final fixed graph's order
supplies s=|G|-|H|+1, rather than the looser |G| bound. -/
theorem partial_amalgam (H : SimpleGraph Z) (G : SimpleGraph Y) (F : SimpleGraph X)
    (out : X→Finset X) (hsize : 2≤Fintype.card Z)
    (hrich : ∀v∈supportH H F out,RichH H F out (Fintype.card Y-Fintype.card Z+1) v)
    (f0 : Z→X) (h0i : Function.Injective f0)
    (h0a : ∀a b,H.Adj a b→(survive F out).Adj (f0 a) (f0 b))
    {S U : Finset Y} (h : Amalgam H G S U) :
    ∃ f : Y→X,GoodAmalgam H G F out S U f := by
  letI : Nonempty Z := Fintype.card_pos_iff.mp (by omega)
  induction h with
  | base e hb =>
    let f := f0 ∘ Function.invFun e
    have hval (a : Z) : f (e a)=f0 a := congrArg f0 (Function.leftInverse_invFun hb.1 a)
    refine ⟨f,?_,?_,?_⟩
    · intro x hx y hy hxy
      obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hy
      exact congrArg e (h0i (by simpa only [hval] using hxy))
    · intro x hx
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
      rw [hval]
      exact universal_supported H F out f0 h0i h0a a (Finset.mem_filter.mp ha).2
    · intro x hx y hy hadj
      obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hy
      rw [hval,hval]
      exact h0a a b ((hb.2 a b).mp hadj)
  | @attach S U e r hp hbl hr hroot hd hcross ih =>
    obtain ⟨f,hfi,hfs,hfa⟩ := ih
    have hrootS : e r∈S := role_inclusion H G hp hroot
    let B := (S.image f).erase (f (e r))
    have hrootIm : f (e r)∈S.image f := Finset.mem_image.mpr ⟨_,hrootS,rfl⟩
    have hsizes : S.card+(Fintype.card Z-1)≤Fintype.card Y := by
      rw [←extras_card e r hbl.1,←Finset.card_union_of_disjoint hd]
      exact Finset.card_le_univ _
    have hpos : 0<(S.image f).card := Finset.card_pos.mpr ⟨_,hrootIm⟩
    have him : (S.image f).card≤S.card := Finset.card_image_le
    have hB : B.card<Fintype.card Y-Fintype.card Z+1 := by
      dsimp [B]
      rw [Finset.card_erase_of_mem hrootIm]
      omega
    obtain ⟨w,hwi,hwa,hwr,hfresh⟩ :=
      fresh_copy H F out _ (f (e r)) (hrich _ (hfs _ hroot)) r hr B hB
    have hnot (a : Z) (ha : a≠r) : w a∉S.image f := by
      intro hh
      exact hfresh a ha (Finset.mem_erase.mpr ⟨fun he=>ha (hwi (he.trans hwr.symm)),hh⟩)
    let f' (x : Y) : X := if x∈extras e r then w (Function.invFun e x) else f x
    have hold (x : Y) (hx : x∈S) : f' x=f x := by
      have hn : x∉extras e r := fun h=>(Finset.disjoint_left.mp hd) hx h
      simp [f',hn]
    have hnew (a : Z) (ha : a≠r) : f' (e a)=w a := by
      have hm := extras_mem hbl.1 ha
      simp [f',hm,Function.leftInverse_invFun hbl.1 a]
    have hblock (a : Z) : f' (e a)=w a := by
      by_cases ha:a=r
      · subst a
        exact (hold _ hrootS).trans hwr.symm
      · exact hnew a ha
    have hNoCross (x : Y) (hx:x∈S) (y : Y) (hy:y∈extras e r)
        (he:f' x=f' y) : False := by
      obtain ⟨a,ha,hea⟩ := extras_preimage hy
      subst y
      rw [hold x hx,hnew a ha] at he
      exact hnot a ha (Finset.mem_image.mpr ⟨x,hx,he⟩)
    refine ⟨f',?_,?_,?_⟩
    · intro x hx y hy he
      rcases Finset.mem_union.mp hx with hxS|hxD
      · rcases Finset.mem_union.mp hy with hyS|hyD
        · exact hfi x hxS y hyS (by simpa [hold x hxS,hold y hyS] using he)
        · exact False.elim (hNoCross x hxS y hyD he)
      · rcases Finset.mem_union.mp hy with hyS|hyD
        · exact False.elim (hNoCross y hyS x hxD he.symm)
        · obtain ⟨a,ha,rfl⟩ := extras_preimage hxD
          obtain ⟨b,hb,rfl⟩ := extras_preimage hyD
          exact congrArg e (hwi (by simpa only [hnew a ha,hnew b hb] using he))
    · intro x hx
      rcases Finset.mem_union.mp hx with hxU|hxR
      · rw [hold x (role_inclusion H G hp hxU)]
        exact hfs x hxU
      · obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hxR
        rw [hblock]
        exact universal_supported H F out w hwi hwa a (Finset.mem_filter.mp ha).2
    · intro x hx y hy hxy
      rcases Finset.mem_union.mp hx with hxS|hxD
      · rcases Finset.mem_union.mp hy with hyS|hyD
        · rw [hold x hxS,hold y hyS]
          exact hfa x hxS y hyS hxy
        · obtain ⟨a,ha,rfl⟩ := extras_preimage hyD
          have he := hcross x hxS _ hyD hxy
          subst x
          rw [hblock,hblock]
          exact hwa r a ((hbl.2 r a).mp hxy)
      · rcases Finset.mem_union.mp hy with hyS|hyD
        · obtain ⟨a,ha,rfl⟩ := extras_preimage hxD
          have he := hcross y hyS _ hxD hxy.symm
          subst y
          rw [hblock,hblock]
          exact hwa a r ((hbl.2 a r).mp hxy)
        · obtain ⟨a,ha,rfl⟩ := extras_preimage hxD
          obtain ⟨b,hb,rfl⟩ := extras_preimage hyD
          rw [hblock,hblock]
          exact hwa a b ((hbl.2 a b).mp hxy)

/-- Rooted universal role is needed only to ensure that any H-copy has
at least one supported point. Otherwise the construction cannot start. -/
theorem sparse_amalgam (H : SimpleGraph Z) (G : SimpleGraph Y) (F : SimpleGraph X)
    (hsize : 2≤Fintype.card Z) (hroot : ∃r,Universal H r)
    (U : Finset Y) (h : Amalgam H G Finset.univ U) (hfree : ¬Embeds G F) :
    ∃ out : X→Finset X,(∀x,(out x).card≤(Fintype.card Y-Fintype.card Z)*(Fintype.card Z-1)) ∧
      ¬Embeds H (survive F out) := by
  let s := Fintype.card Y-Fintype.card Z+1
  obtain ⟨out,hb,hr⟩ := stripH H F s hsize
  refine ⟨out,?_,?_⟩
  · intro x
    have hh := hb x
    change (out x).card≤(s-1)*(Fintype.card Z-1) at hh
    simpa [s] using hh
  · rintro ⟨f0,hi,ha⟩
    obtain ⟨f,hfi,_,hfa⟩ := partial_amalgam H G F out hsize hr f0 hi ha h
    exact hfree ⟨f,fun x y h=>hfi x (Finset.mem_univ _) y (Finset.mem_univ _) h,
      fun x y h=>(hfa x (Finset.mem_univ _) y (Finset.mem_univ _) h).1⟩

#print axioms role_inclusion
#print axioms extras_card
#print axioms seed_copy
#print axioms partial_amalgam
#print axioms sparse_amalgam
end
end WildRamseyUniversalAmalgam
