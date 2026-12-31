import OPL144NativeProducts
import Mathlib.FieldTheory.Finiteness

namespace OPL144
noncomputable section

theorem zero_combination (xs : List Nat) : 0 ∈ combinations xs := by
  induction xs with
  | nil => simp [combinations]
  | cons a xs ih => simp [combinations, ih]

theorem combinations_xor {xs : List Nat} {a b : Nat}
    (ha : a ∈ combinations xs) (hb : b ∈ combinations xs) :
    Nat.xor a b ∈ combinations xs := by
  induction xs generalizing a b with
  | nil => simp [combinations] at ha hb ⊢; subst a; subst b; decide
  | cons x xs ih =>
      simp only [combinations, List.mem_append, List.mem_map] at ha hb ⊢
      rcases ha with ha | ⟨a',ha,rfl⟩ <;> rcases hb with hb | ⟨b',hb,rfl⟩
      · exact Or.inl (ih ha hb)
      · exact Or.inr ⟨Nat.xor a b', ih ha hb, by simp only [Nat.xor_eq]; ac_rfl⟩
      · exact Or.inr ⟨Nat.xor a' b, ih ha hb, by simp only [Nat.xor_eq]; ac_rfl⟩
      · have he : (x ^^^ a') ^^^ (x ^^^ b') = a' ^^^ b' := by
          calc
            _ = (x ^^^ x) ^^^ (a' ^^^ b') := by ac_rfl
            _ = _ := by simp
        exact Or.inl (by simpa only [Nat.xor_eq, he] using ih ha hb)

theorem combinations_length (xs : List Nat) : (combinations xs).length=2^xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [combinations, ih, Nat.pow_succ, Nat.mul_comm, two_mul]

/-- Literal F₂-subspace in the native quotient field, using its exact list of codes. -/
def codedSpace (m p : Nat) (xs : List Nat) :
    Submodule (ZMod 2) (QuotientRing m p) where
  carrier := {z | ∃ a ∈ combinations xs, qCode m p a = z}
  zero_mem' := ⟨0,zero_combination xs,qCode_zero m p⟩
  add_mem' := by
    rintro z w ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩
    exact ⟨Nat.xor a b, combinations_xor ha hb, qCode_xor m p a b⟩
  smul_mem' := by
    intro c z hz
    rcases zmod2_cases c with rfl | rfl
    · simpa using (show ∃ a ∈ combinations xs, qCode m p a = (0 : QuotientRing m p) from
        ⟨0,zero_combination xs,qCode_zero m p⟩)
    · simpa using hz

theorem codedSpace_finrank {m p : Nat} (hp : 2^m≤p) (hp' : p<2^(m+1))
    {xs : List Nat} (hx : ∀ z ∈ xs, z<2^m) (hn : (combinations xs).Nodup) :
    Module.finrank (ZMod 2) (codedSpace m p xs) = xs.length := by
  classical
  let l := (combinations xs).map (qCode m p)
  have hnd : l.Nodup := by
    dsimp [l]
    rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
    apply List.Pairwise.imp_of_mem _ hn
    intro a b ha hb hne he
    exact hne (qCode_inj hp hp' (combinations_lt hx a ha) (combinations_lt hx b hb) he)
  let s := l.toFinset
  have hmem : ∀ x, x ∈ s ↔ x ∈ codedSpace m p xs := by
    intro x
    simp [s,l,codedSpace]
  letI : Fintype (codedSpace m p xs) := Fintype.ofFinset s hmem
  have hcard : Fintype.card (codedSpace m p xs) = 2^xs.length := by
    calc
      Fintype.card (codedSpace m p xs) = s.card :=
        Fintype.card_of_finset' (p := (codedSpace m p xs : Set (QuotientRing m p))) s hmem
      _ = l.length := List.toFinset_card_of_nodup hnd
      _ = 2^xs.length := by simp [l, combinations_length]
  have hpow : 2^xs.length = 2^(Module.finrank (ZMod 2) (codedSpace m p xs)) := by
    rw [← hcard, Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card 2]
  rcases lt_trichotomy (Module.finrank (ZMod 2) (codedSpace m p xs)) xs.length with h|h|h
  · exact False.elim ((Nat.pow_lt_pow_right (by decide : 1<2) h).ne hpow.symm)
  · exact h
  · exact False.elim ((Nat.pow_lt_pow_right (by decide : 1<2) h).ne hpow)

theorem nonzero_code_of_mem {m p : Nat} {xs : List Nat} {z : QuotientRing m p}
    (hz : z ∈ codedSpace m p xs) (hn : z≠0) :
    ∃ a ∈ nonzeroCombinations xs, qCode m p a=z := by
  obtain ⟨a,ha,he⟩ := hz
  have ha0 : a≠0 := by
    intro h
    subst a
    exact hn (he.symm.trans (qCode_zero m p))
  exact ⟨a, List.mem_filter.mpr ⟨ha,by simpa using ha0⟩,he⟩

theorem codedSpaces_product_inj {m p : Nat} (hp : 2^m≤p) (hp' : p<2^(m+1))
    {xs ys : List Nat} (hx : ∀ a∈xs,a<2^m) (hN : (products m p xs ys).Nodup)
    {a b c d : QuotientRing m p}
    (ha : a ∈ codedSpace m p xs) (hb : b ∈ codedSpace m p ys)
    (hc : c ∈ codedSpace m p xs) (hd : d ∈ codedSpace m p ys)
    (ha0 : a≠0) (hb0 : b≠0) (hc0 : c≠0) (hd0 : d≠0)
    (he : a*b=c*d) : a=c ∧ b=d := by
  obtain ⟨a',ha',rfl⟩ := nonzero_code_of_mem ha ha0
  obtain ⟨b',hb',rfl⟩ := nonzero_code_of_mem hb hb0
  obtain ⟨c',hc',rfl⟩ := nonzero_code_of_mem hc hc0
  obtain ⟨d',hd',rfl⟩ := nonzero_code_of_mem hd hd0
  obtain ⟨h1,h2⟩ := native_products_injective hp hp' hx hN ha' hb' hc' hd' he
  simp [h1,h2]

/-- Native 4-dimensional F₂-spaces of the precise geometric sufficient
    condition in Alfarano–Jurrius–Neri–Zullo, Proposition 4.5. -/
theorem native11_spaces :
    ∃ U V : Submodule (ZMod 2) (QuotientRing 11 2053),
      Module.finrank (ZMod 2) U=4 ∧ Module.finrank (ZMod 2) V=4 ∧
      ∀ a∈U, ∀ b∈V, ∀ c∈U, ∀ d∈V,
        a≠0 → b≠0 → c≠0 → d≠0 → a*b=c*d → a=c ∧ b=d := by
  refine ⟨codedSpace 11 2053 A, codedSpace 11 2053 B11, ?_, ?_, ?_⟩
  · exact codedSpace_finrank (by decide) (by decide) (by decide) A_independent_code
  · exact codedSpace_finrank (by decide) (by decide) (by decide) B11_independent_code
  · intro a ha b hb c hc d hd ha0 hb0 hc0 hd0 he
    exact codedSpaces_product_inj (by decide) (by decide) (by decide)
      all11_products_distinct ha hb hc hd ha0 hb0 hc0 hd0 he

theorem native13_spaces :
    ∃ U V : Submodule (ZMod 2) (QuotientRing 13 8219),
      Module.finrank (ZMod 2) U=4 ∧ Module.finrank (ZMod 2) V=4 ∧
      ∀ a∈U, ∀ b∈V, ∀ c∈U, ∀ d∈V,
        a≠0 → b≠0 → c≠0 → d≠0 → a*b=c*d → a=c ∧ b=d := by
  refine ⟨codedSpace 13 8219 A, codedSpace 13 8219 B13, ?_, ?_, ?_⟩
  · exact codedSpace_finrank (by decide) (by decide) (by decide) A_independent_code
  · exact codedSpace_finrank (by decide) (by decide) (by decide) B13_independent_code
  · intro a ha b hb c hc d hd ha0 hb0 hc0 hd0 he
    exact codedSpaces_product_inj (by decide) (by decide) (by decide)
      all13_products_distinct ha hb hc hd ha0 hb0 hc0 hd0 he

end
end OPL144
