import LovaszBipartiteBasisOps

namespace LovaszMin.BipartiteBasis
open Classical
noncomputable section

theorem sub_perfect_reverse {V : Type*} {G : SimpleGraph V} {a b q : V}
    (hab : G.Adj a b)
    (h : NativePerfect (subdivide G a b) {Sum.inl q}) : NativePerfect G {q} := by
  obtain ⟨P,hP⟩ := h
  let f : V⊕Bool := .inr false
  let t : V⊕Bool := .inr true
  have hft : f≠t := by simp [f,t]
  have hn : a≠b := G.ne_of_adj hab
  by_cases hmid : P f t
  · have avoid (x : V) (z : Bool) : ¬P (.inl x) (.inr z) := by
      intro h
      cases z
      · have he := pairing_unique hP (hP.1 _ _ h) hmid
        simp [t] at he
      · have he := pairing_unique hP (hP.1 _ _ h) (hP.1 _ _ hmid)
        simp [f] at he
    refine ⟨fun x y=>P (.inl x) (.inl y),fun _ _ h=>hP.1 _ _ h,?_,?_⟩
    · intro x y h
      obtain ⟨hx,hy,he⟩ := hP.2.1 _ _ h
      exact ⟨by simpa using hx,by simpa using hy,he.1⟩
    · intro x hx
      have hh : (Sum.inl x : V⊕Bool)∉({Sum.inl q}:Finset (V⊕Bool)) := by simpa using hx
      obtain ⟨y,hy,hu⟩ := hP.2.2 _ hh
      cases y with
      | inl y => exact ⟨y,hy,fun z hz=>Sum.inl.inj (hu _ hz)⟩
      | inr y => exact False.elim (avoid x y hy)
  · have hF : P f (.inl a) := by
      obtain ⟨y,hy,_⟩ := hP.2.2 f (by simp [f])
      cases y with
      | inl x =>
        have he := (hP.2.1 _ _ hy).2.2
        change x=a at he
        rwa [←he]
      | inr z =>
        cases z
        · exact False.elim ((hP.2.1 _ _ hy).2.2 rfl)
        · exact False.elim (hmid hy)
    have hT : P t (.inl b) := by
      obtain ⟨y,hy,_⟩ := hP.2.2 t (by simp [t])
      cases y with
      | inl x =>
        have he := (hP.2.1 _ _ hy).2.2
        change x=b at he
        rwa [←he]
      | inr z =>
        cases z
        · exact False.elim (hmid (hP.1 _ _ hy))
        · exact False.elim ((hP.2.1 _ _ hy).2.2 rfl)
    have hqa : a≠q := by simpa using (hP.2.1 _ _ hF).2.1
    have hqb : b≠q := by simpa using (hP.2.1 _ _ hT).2.1
    have noOldA (x : V) : ¬P (.inl a) (.inl x) := by
      intro he
      have hh := pairing_unique hP he (hP.1 _ _ hF)
      simp [f] at hh
    have noOldB (x : V) : ¬P (.inl b) (.inl x) := by
      intro he
      have hh := pairing_unique hP he (hP.1 _ _ hT)
      simp [t] at hh
    let R (x y : V) := P (.inl x) (.inl y) ∨ (x=a ∧ y=b) ∨ (x=b ∧ y=a)
    refine ⟨R,?_,?_,?_⟩
    · intro x y h
      rcases h with he|⟨hxa,hyb⟩|⟨hxb,hya⟩
      · exact Or.inl (hP.1 _ _ he)
      · exact Or.inr (Or.inr ⟨hyb,hxa⟩)
      · exact Or.inr (Or.inl ⟨hya,hxb⟩)
    · intro x y h
      rcases h with he|⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · obtain ⟨hx,hy,he⟩ := hP.2.1 _ _ he
        exact ⟨by simpa using hx,by simpa using hy,he.1⟩
      · exact ⟨by simpa using hqa,by simpa using hqb,hab⟩
      · exact ⟨by simpa using hqb,by simpa using hqa,hab.symm⟩
    · intro x hx
      by_cases hxa:x=a
      · subst x
        refine ⟨b,Or.inr (Or.inl ⟨rfl,rfl⟩),?_⟩
        intro z h
        rcases h with he|⟨_,he⟩|⟨he,_⟩
        · exact False.elim (noOldA _ he)
        · exact he
        · exact False.elim (hn he)
      by_cases hxb:x=b
      · subst x
        refine ⟨a,Or.inr (Or.inr ⟨rfl,rfl⟩),?_⟩
        intro z h
        rcases h with he|⟨he,_⟩|⟨_,he⟩
        · exact False.elim (noOldB _ he)
        · exact False.elim (hn he.symm)
        · exact he
      have hh : (Sum.inl x : V⊕Bool)∉({Sum.inl q}:Finset (V⊕Bool)) := by simpa using hx
      obtain ⟨y,hy,hu⟩ := hP.2.2 _ hh
      cases y with
      | inl y =>
        refine ⟨y,Or.inl hy,?_⟩
        intro z h
        rcases h with he|⟨he,_⟩|⟨he,_⟩
        · exact Sum.inl.inj (hu _ he)
        · exact False.elim (hxa he)
        · exact False.elim (hxb he)
      | inr z =>
        have he := (hP.2.1 _ _ hy).2.2
        cases z
        · exact False.elim (hxa he)
        · exact False.elim (hxb he)

theorem sub_perfect {V : Type*} {G : SimpleGraph V} {a b q : V} (hab : G.Adj a b) :
    NativePerfect (subdivide G a b) {Sum.inl q} ↔ NativePerfect G {q} :=
  ⟨sub_perfect_reverse hab,sub_perfect_forward hab⟩

#print axioms sub_perfect_reverse
#print axioms sub_perfect
end
end LovaszMin.BipartiteBasis
