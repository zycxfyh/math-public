import LovaszBipartiteSharp

namespace LovaszMin.BipartiteBasis
open Classical
noncomputable section

-- Exact geometric generators, on the actual native simple graphs.
def addPair {V : Type*} (G : SimpleGraph V) : SimpleGraph (V ⊕ Bool) where
  Adj x y := match x,y with
    | .inl x,.inl y => G.Adj x y
    | .inr x,.inr y => x ≠ y
    | _,_ => False
  symm := by constructor; rintro (x|x) (y|y) h <;> first | exact h.symm | exact h
  loopless := by constructor; rintro (x|x) h; exact G.loopless.irrefl x h; exact h rfl

def subdivide {V : Type*} (G : SimpleGraph V) (a b : V) : SimpleGraph (V ⊕ Bool) where
  Adj x y := match x,y with
    | .inl x,.inl y => (nativeRemove G a b).Adj x y
    | .inl x,.inr c => x = (if c then b else a)
    | .inr c,.inl x => x = (if c then b else a)
    | .inr x,.inr y => x ≠ y
  symm := by constructor; rintro (x|x) (y|y) h <;> first | exact h | exact h.symm
  loopless := by constructor; rintro (x|x) h; exact (nativeRemove G a b).loopless.irrefl x h; exact h rfl

theorem pairing_unique {V : Type*} {G : SimpleGraph V} {q : V} {P : V→V→Prop}
    (h : NativePairing G {q} P) {a b c : V} (hab : P a b) (hac : P a c) : b=c := by
  obtain ⟨x,hx,hu⟩ := h.2.2 a (h.2.1 _ _ hab).1
  exact (hu _ hab).trans (hu _ hac).symm

theorem perfect_pull {X Y : Type*} {A : SimpleGraph X} {B : SimpleGraph Y}
    (f : A ≃g B) (r : X) : NativePerfect B {f r} → NativePerfect A {r} := by
  rintro ⟨P,hP⟩
  refine ⟨fun x y=> P (f x) (f y), ?_, ?_, ?_⟩
  · exact fun _ _ h=>hP.1 _ _ h
  · intro x y h
    obtain ⟨hx,hy,he⟩ := hP.2.1 _ _ h
    exact ⟨by simpa using hx,by simpa using hy,f.map_adj_iff.mp he⟩
  · intro x hx
    have hx' : f x∉({f r}:Finset Y) := by simpa using hx
    obtain ⟨y,hy,huniq⟩ := hP.2.2 _ hx'
    refine ⟨f.symm y,by simpa using hy,?_⟩
    intro z hz
    exact f.injective (by simpa using huniq _ hz)

theorem perfect_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (q : V) : NativePerfect G {q} ↔ NativePerfect H {e q} :=
  ⟨fun h=>perfect_pull e.symm (e q) (by simpa using h),perfect_pull e q⟩

theorem addPair_perfect {V : Type*} (G : SimpleGraph V) (q : V) :
    NativePerfect (addPair G) {Sum.inl q} ↔ NativePerfect G {q} := by
  constructor
  · rintro ⟨P,hP⟩
    refine ⟨fun x y=>P (.inl x) (.inl y),fun _ _ h=>hP.1 _ _ h,?_,?_⟩
    · intro x y h
      obtain ⟨hx,hy,he⟩ := hP.2.1 _ _ h
      exact ⟨by simpa using hx,by simpa using hy,he⟩
    · intro x hx
      have hh : (Sum.inl x : V⊕Bool)∉({Sum.inl q}:Finset (V⊕Bool)) := by simpa using hx
      obtain ⟨y,hy,hu⟩ := hP.2.2 _ hh
      cases y with
      | inl y => exact ⟨y,hy,fun z hz=>Sum.inl.inj (hu _ hz)⟩
      | inr y => exact False.elim (hP.2.1 _ _ hy).2.2
  · rintro ⟨P,hP⟩
    let Q : V⊕Bool → V⊕Bool → Prop := fun x y=>match x,y with
      | .inl x,.inl y=>P x y
      | .inr x,.inr y=>x≠y
      | _,_=>False
    refine ⟨Q,?_,?_,?_⟩
    · rintro (x|x) (y|y) h <;> first | exact hP.1 _ _ h | exact h | exact h.symm
    · rintro (x|x) (y|y) h
      · obtain ⟨hx,hy,he⟩ := hP.2.1 _ _ h
        exact ⟨by simpa using hx,by simpa using hy,he⟩
      · exact False.elim h
      · exact False.elim h
      · exact ⟨by simp,by simp,h⟩
    · rintro (x|x) hx
      · obtain ⟨y,hy,hu⟩ := hP.2.2 x (by simpa using hx)
        refine ⟨.inl y,hy,?_⟩
        rintro (z|z) hz
        · exact congrArg Sum.inl (hu _ hz)
        · exact False.elim hz
      · refine ⟨.inr (!x),by cases x <;> simp [Q],?_⟩
        rintro (z|z) hz
        · exact False.elim hz
        · change x≠z at hz
          cases x <;> cases z <;> simp_all

theorem sub_perfect_forward {V : Type*} {G : SimpleGraph V} {a b q : V}
    (hab : G.Adj a b) (h : NativePerfect G {q}) :
    NativePerfect (subdivide G a b) {Sum.inl q} := by
  obtain ⟨P,hP⟩ := h
  have hn : a≠b := G.ne_of_adj hab
  by_cases he : P a b
  · have hqa : a≠q := by simpa using (hP.2.1 _ _ he).1
    have hqb : b≠q := by simpa using (hP.2.1 _ _ he).2.1
    have her := hP.1 _ _ he
    let Q : V⊕Bool → V⊕Bool → Prop := fun x y=>match x,y with
      | .inl x,.inl y=>P x y ∧ x≠a ∧ x≠b ∧ y≠a ∧ y≠b
      | .inl x,.inr c=> x=(if c then b else a)
      | .inr c,.inl x=> x=(if c then b else a)
      | _,_=>False
    refine ⟨Q,?_,?_,?_⟩
    · rintro (x|x) (y|y) h
      · exact ⟨hP.1 _ _ h.1,h.2.2.2.1,h.2.2.2.2,h.2.1,h.2.2.1⟩
      · exact h
      · exact h
      · exact h
    · rintro (x|x) (y|y) h
      · obtain ⟨hx,hy,hxy⟩ := hP.2.1 _ _ h.1
        exact ⟨by simpa using hx,by simpa using hy,hxy,by rintro (⟨hxa,_⟩|⟨hxb,_⟩); exact h.2.1 hxa; exact h.2.2.1 hxb⟩
      · cases y <;> simp_all [Q,subdivide]
      · cases x <;> simp_all [Q,subdivide]
      · exact False.elim h
    · rintro (x|x) hx
      · by_cases hxa:x=a
        · subst x
          refine ⟨.inr false,rfl,?_⟩
          rintro (z|z) hz
          · exact False.elim (hz.2.1 rfl)
          · cases z
            · rfl
            · exact False.elim (hn hz)
        by_cases hxb:x=b
        · subst x
          refine ⟨.inr true,rfl,?_⟩
          rintro (z|z) hz
          · exact False.elim (hz.2.2.1 rfl)
          · cases z
            · exact False.elim (hn hz.symm)
            · rfl
        obtain ⟨y,hy,hu⟩ := hP.2.2 x (by simpa using hx)
        have hya : y≠a := by intro hh; subst y; exact hxb (pairing_unique hP (hP.1 _ _ hy) he)
        have hyb : y≠b := by intro hh; subst y; exact hxa (pairing_unique hP (hP.1 _ _ hy) her)
        refine ⟨.inl y,⟨hy,hxa,hxb,hya,hyb⟩,?_⟩
        rintro (z|z) hz
        · exact congrArg Sum.inl (hu _ hz.1)
        · cases z
          · exact False.elim (hxa hz)
          · exact False.elim (hxb hz)
      · refine ⟨.inl (if x then b else a),rfl,?_⟩
        rintro (z|z) hz
        · exact congrArg Sum.inl hz
        · exact False.elim hz
  · have hne : ¬P b a := fun h=>he (hP.1 _ _ h)
    let Q : V⊕Bool → V⊕Bool → Prop := fun x y=>match x,y with
      | .inl x,.inl y=>P x y
      | .inr x,.inr y=>x≠y
      | _,_=>False
    refine ⟨Q,?_,?_,?_⟩
    · rintro (x|x) (y|y) h <;> first | exact hP.1 _ _ h | exact h | exact h.symm
    · rintro (x|x) (y|y) h
      · obtain ⟨hx,hy,hxy⟩ := hP.2.1 _ _ h
        refine ⟨by simpa using hx,by simpa using hy,hxy,?_⟩
        rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
        · exact he h
        · exact hne h
      · exact False.elim h
      · exact False.elim h
      · exact ⟨by simp,by simp,h⟩
    · rintro (x|x) hx
      · obtain ⟨y,hy,hu⟩ := hP.2.2 x (by simpa using hx)
        refine ⟨.inl y,hy,?_⟩
        rintro (z|z) hz
        · exact congrArg Sum.inl (hu _ hz)
        · exact False.elim hz
      · refine ⟨.inr (!x),by cases x <;> simp [Q],?_⟩
        rintro (z|z) hz
        · exact False.elim hz
        · change x≠z at hz
          cases x <;> cases z <;> simp_all

#print axioms perfect_iso
#print axioms addPair_perfect
#print axioms sub_perfect_forward
end
end LovaszMin.BipartiteBasis
