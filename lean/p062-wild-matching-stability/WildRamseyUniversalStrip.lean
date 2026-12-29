import WildRamseyLeafTransfer

namespace WildRamseyUniversalStrip
open Classical WildRamseyPacking WildRamseyRootedStrip WildRamseyOrderedBlocks
noncomputable section
variable {Z X : Type*} [Fintype Z] [DecidableEq Z] [Fintype X] [DecidableEq X]

def Universal (H : SimpleGraph Z) (r : Z) : Prop := ∀u,u≠r→H.Adj r u

/-- Actual injective H-copy, its universal root at v and the exact set of
outside-root image points. This is not just a list of root neighbors. -/
def RootCopy (H : SimpleGraph Z) (F : SimpleGraph X) (v : X) (A : Finset X) : Prop :=
  ∃ (e : Z→X) (r : Z),Function.Injective e ∧
    (∀a b,H.Adj a b→F.Adj (e a) (e b)) ∧ Universal H r ∧ e r=v ∧
    A=(Finset.univ.image e).erase v

theorem root_card {H : SimpleGraph Z} {F : SimpleGraph X} {v : X} {A : Finset X}
    (h : RootCopy H F v A) : A.card=Fintype.card Z-1 := by
  obtain ⟨e,r,he,hf,hu,hr,rfl⟩ := h
  have hv : v∈Finset.univ.image e := Finset.mem_image.mpr ⟨r,Finset.mem_univ _,hr⟩
  rw [Finset.card_erase_of_mem hv,Finset.card_image_of_injective _ he,Finset.card_univ]

theorem root_absent {H : SimpleGraph Z} {F : SimpleGraph X} {v : X} {A : Finset X}
    (h : RootCopy H F v A) : v∉A := by
  obtain ⟨e,r,he,hf,hu,hr,rfl⟩ := h
  simp

theorem root_edges {H : SimpleGraph Z} {F : SimpleGraph X} {v : X} {A : Finset X}
    (h : RootCopy H F v A) : ∀x∈A,F.Adj v x := by
  obtain ⟨e,r,he,hf,hu,hr,rfl⟩ := h
  intro x hx
  obtain ⟨hn,hi⟩ := Finset.mem_erase.mp hx
  obtain ⟨a,ha,hea⟩ := Finset.mem_image.mp hi
  have hne : a≠r := fun h=>hn (hea.symm.trans ((congrArg e h).trans hr))
  rw [←hr,←hea]
  exact hf r a (hu a hne)

theorem root_mono {H : SimpleGraph Z} {F G : SimpleGraph X}
    (h : ∀x y,F.Adj x y→G.Adj x y) {v : X} {A : Finset X} :
    RootCopy H F v A → RootCopy H G v A := by
  rintro ⟨e,r,he,hf,hu,hr,hA⟩
  exact ⟨e,r,he,fun a b hab=>h _ _ (hf a b hab),hu,hr,hA⟩

def familyH (H : SimpleGraph Z) (G : SimpleGraph X) (out : X→Finset X) (v : X) :
    Finset (Finset X) := Finset.univ.powerset.filter (RootCopy H (survive G out) v)

theorem mem_familyH {H : SimpleGraph Z} {G : SimpleGraph X} {out : X→Finset X}
    {v : X} {A : Finset X} : A∈familyH H G out v ↔ RootCopy H (survive G out) v A := by
  simp [familyH]

theorem familyH_mono (H : SimpleGraph Z) (G : SimpleGraph X)
    {a b : X→Finset X} (h : Extends a b) (v : X) :
    familyH H G b v⊆familyH H G a v := by
  intro A hA
  exact mem_familyH.mpr (root_mono (F:=survive G b) (G:=survive G a) (fun x y hh=>⟨hh.1,
    fun hx=>hh.2.1 (h x hx),fun hy=>hh.2.2 (h y hy)⟩) (mem_familyH.mp hA))

def supportH (H : SimpleGraph Z) (G : SimpleGraph X) (out : X→Finset X) : Finset X :=
  Finset.univ.filter (fun v=>(familyH H G out v).Nonempty)

theorem mem_supportH {H : SimpleGraph Z} {G : SimpleGraph X} {out : X→Finset X} {v : X} :
    v∈supportH H G out ↔ (familyH H G out v).Nonempty := by simp [supportH]

theorem supportH_mono (H : SimpleGraph Z) (G : SimpleGraph X)
    {a b : X→Finset X} (h : Extends a b) : supportH H G b⊆supportH H G a := by
  intro v hv
  obtain ⟨A,hA⟩ := mem_supportH.mp hv
  exact mem_supportH.mpr ⟨A,familyH_mono H G h v hA⟩

def RichH (H : SimpleGraph Z) (G : SimpleGraph X) (out : X→Finset X)
    (s : ℕ) (v : X) : Prop :=
  ∃ P : Finset (Finset X),P⊆familyH H G out v ∧ PairwiseDisjointFamily P ∧ s≤P.card

def SpentH (H : SimpleGraph Z) (G : SimpleGraph X) (out : X→Finset X) : Prop :=
  ∀x,(out x).Nonempty→x∉supportH H G out

/-- Exact sparse deletion generalizes the verified clique argument: the
universal-root edge implication is the only needed structural guard. -/
theorem poorH_step (H : SimpleGraph Z) (G : SimpleGraph X) (s : ℕ)
    (hsize : 2≤Fintype.card Z) (out : X→Finset X)
    (hb : Bounded out (Fintype.card Z-1) s) (hs : SpentH H G out)
    (v : X) (hv : v∈supportH H G out) (hp : ¬RichH H G out s v) :
    ∃ out' : X→Finset X,Extends out out' ∧ Bounded out' (Fintype.card Z-1) s ∧
      SpentH H G out' ∧ (supportH H G out').card<(supportH H G out).card := by
  let t := Fintype.card Z-1
  have hn (A : Finset X) (hA : A∈familyH H G out v) : A.Nonempty := by
    apply Finset.card_pos.mp
    rw [root_card (mem_familyH.mp hA)]
    omega
  obtain ⟨P,hP,hd,hcover⟩ := maximal_pack (familyH H G out v) hn
  have hlt : P.card<s := by
    by_contra h
    exact hp ⟨P,hP,hd,by omega⟩
  have hEmpty : out v=∅ := by
    by_contra h
    exact hs v (Finset.nonempty_iff_ne_empty.mpr h) hv
  let U := P.biUnion id
  let out' (x : X) := if x=v then U else out x
  have hext : Extends out out' := by
    intro x y hy
    by_cases hx : x=v
    · subst x
      simp [hEmpty] at hy
    · simpa [out',hx] using hy
  have hU : U.card≤(s-1)*t := by
    calc
      U.card≤P.card*t := pack_union_card_bound P t
        (fun A hA=>le_of_eq (root_card (mem_familyH.mp (hP hA))))
      _≤(s-1)*t := Nat.mul_le_mul_right t (by omega)
  have hnew : Bounded out' t s := by
    intro x
    by_cases hx : x=v
    · simpa [out',hx] using hU
    · simpa [out',hx] using hb x
  have hkill : v∉supportH H G out' := by
    intro h
    obtain ⟨A,hA⟩ := mem_supportH.mp h
    have hOld := familyH_mono H G hext v hA
    obtain ⟨B,hB,hAB⟩ := hcover A hOld
    obtain ⟨x,hxA,hxB⟩ := Finset.not_disjoint_iff.mp hAB
    have hxU : x∈U := Finset.mem_biUnion.mpr ⟨B,hB,hxB⟩
    have ha := root_edges (mem_familyH.mp hA) x hxA
    have hx' : x∈out' v := by simpa [out'] using hxU
    exact ha.2.1 hx'
  have hspent : SpentH H G out' := by
    intro x hx
    by_cases hxv : x=v
    · simpa [hxv] using hkill
    · have hxold : (out x).Nonempty := by simpa [out',hxv] using hx
      exact fun hh=>hs x hxold (supportH_mono H G hext hh)
  have herase : supportH H G out'⊆(supportH H G out).erase v := by
    intro x hx
    refine Finset.mem_erase.mpr ⟨?_,supportH_mono H G hext hx⟩
    intro he
    exact hkill (he ▸ hx)
  exact ⟨out',hext,hnew,hspent,(Finset.card_le_card herase).trans_lt
    (Finset.card_erase_lt_of_mem hv)⟩

theorem stripH_from (H : SimpleGraph Z) (G : SimpleGraph X) (s : ℕ)
    (hsize : 2≤Fintype.card Z) :
    ∀ out : X→Finset X,Bounded out (Fintype.card Z-1) s→SpentH H G out→
      ∃ out' : X→Finset X,Extends out out' ∧ Bounded out' (Fintype.card Z-1) s ∧
        ∀v∈supportH H G out',RichH H G out' s v := by
  suffices h : ∀m,∀out : X→Finset X,(supportH H G out).card=m→
      Bounded out (Fintype.card Z-1) s→SpentH H G out→
      ∃ out' : X→Finset X,Extends out out' ∧ Bounded out' (Fintype.card Z-1) s ∧
        ∀v∈supportH H G out',RichH H G out' s v by
    intro out hb hs
    exact h _ out rfl hb hs
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro out hm hb hs
    by_cases good : ∀v∈supportH H G out,RichH H G out s v
    · exact ⟨out,fun x=>Finset.Subset.rfl,hb,good⟩
    · push_neg at good
      obtain ⟨v,hv,hp⟩ := good
      obtain ⟨out',he,hb',hs',hlt⟩ := poorH_step H G s hsize out hb hs v hv hp
      obtain ⟨out'',he',hb'',hg⟩ := ih _ (by omega) out' rfl hb' hs'
      exact ⟨out'',fun x=>(he x).trans (he' x),hb'',hg⟩

theorem stripH (H : SimpleGraph Z) (G : SimpleGraph X) (s : ℕ)
    (hsize : 2≤Fintype.card Z) :
    ∃ out : X→Finset X,Bounded out (Fintype.card Z-1) s ∧
      ∀v∈supportH H G out,RichH H G out s v := by
  obtain ⟨out,_,hb,hg⟩ := stripH_from H G s hsize (fun _=>∅)
    (by intro x; simp [Bounded]) (by intro x hx;simp at hx)
  exact ⟨out,hb,hg⟩

#print axioms root_card
#print axioms root_edges
#print axioms root_mono
#print axioms poorH_step
#print axioms stripH
end
end WildRamseyUniversalStrip
