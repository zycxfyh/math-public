import OPL144Irreducible
import OPL144Audit

namespace OPL144
noncomputable section

def codePairs (xs ys : List Nat) : List (Nat × Nat) :=
  (nonzeroCombinations xs).flatMap fun a =>
    (nonzeroCombinations ys).map fun b => (a,b)

theorem products_eq_pair_map (m p : Nat) (xs ys : List Nat) :
    (codePairs xs ys).map (fun z => mulCode m p z.1 z.2) = products m p xs ys := by
  simp [codePairs, products, List.map_flatMap, List.map_map, Function.comp_def]

theorem codePair_mem {xs ys : List Nat} {a b : Nat}
    (ha : a ∈ nonzeroCombinations xs) (hb : b ∈ nonzeroCombinations ys) :
    (a,b) ∈ codePairs xs ys := by
  apply List.mem_flatMap.mpr
  exact ⟨a,ha,List.mem_map.mpr ⟨b,hb,rfl⟩⟩

theorem combinations_lt {m : Nat} {xs : List Nat}
    (h : ∀ a ∈ xs, a < 2^m) : ∀ a ∈ combinations xs, a < 2^m := by
  induction xs with
  | nil => intro a ha; simp [combinations] at ha; subst a; exact Nat.two_pow_pos _
  | cons x xs ih =>
      intro a ha
      have hx : x < 2^m := h x (by simp)
      have hs : ∀ b ∈ combinations xs, b < 2^m :=
        ih (fun b hb => h b (by simp [hb]))
      simp only [combinations, List.mem_append, List.mem_map] at ha
      rcases ha with ha | ⟨b,hb,rfl⟩
      · exact hs a ha
      · exact Nat.xor_lt_two_pow hx (hs b hb)

theorem nonzeroComb_lt {m : Nat} {xs : List Nat}
    (h : ∀ a ∈ xs, a < 2^m) {a : Nat} (ha : a ∈ nonzeroCombinations xs) :
    a < 2^m := combinations_lt h a (List.mem_filter.mp ha).1

theorem nodup_map_injOn {α β : Type*} {f : α→β} {l : List α}
    (h : (l.map f).Nodup) {a b : α} (ha : a∈l) (hb : b∈l)
    (he : f a=f b) : a=b := by
  obtain ⟨i,hi,hea⟩ := List.mem_iff_getElem.mp ha
  obtain ⟨j,hj,heb⟩ := List.mem_iff_getElem.mp hb
  have hi' : i < (l.map f).length := by simpa
  have hj' : j < (l.map f).length := by simpa
  have hidx : i=j := h.eq_of_getElem_eq hi' hj' (by simpa [hea,heb] using he)
  subst j
  exact hea.symm.trans heb

/-- The finite certificate now has literal multiplication in the native quotient,
    not merely a custom arithmetic operation. -/
theorem native_products_injective {m p : Nat} (hp : 2^m≤p) (hp' : p<2^(m+1))
    {xs ys : List Nat} (hx : ∀ a ∈ xs, a<2^m)
    (hN : (products m p xs ys).Nodup)
    {a b c d : Nat} (ha : a ∈ nonzeroCombinations xs)
    (hb : b ∈ nonzeroCombinations ys) (hc : c ∈ nonzeroCombinations xs)
    (hd : d ∈ nonzeroCombinations ys)
    (he : qCode m p a * qCode m p b = qCode m p c * qCode m p d) :
    a=c ∧ b=d := by
  have hla := nonzeroComb_lt hx ha
  have hlc := nonzeroComb_lt hx hc
  rw [← qCode_mulCode hp hp' hla, ← qCode_mulCode hp hp' hlc] at he
  have hcode := qCode_inj hp hp'
    (mulBits_lt hp hp' m a b hla) (mulBits_lt hp hp' m c d hlc) he
  have hn : ((codePairs xs ys).map (fun z => mulCode m p z.1 z.2)).Nodup := by
    rw [products_eq_pair_map]
    exact hN
  have hpairs : (a,b) = (c,d) :=
    nodup_map_injOn hn (codePair_mem ha hb) (codePair_mem hc hd) hcode
  exact Prod.mk.inj hpairs

theorem native_product_nonzero {m p : Nat} (hp : 2^m≤p) (hp' : p<2^(m+1))
    {xs ys : List Nat} (hx : ∀ a ∈ xs, a<2^m)
    (hn : (products m p xs ys).all (fun a => a != 0) = true)
    {a b : Nat} (ha : a ∈ nonzeroCombinations xs) (hb : b ∈ nonzeroCombinations ys) :
    qCode m p a * qCode m p b ≠ 0 := by
  intro he
  have hla := nonzeroComb_lt hx ha
  rw [← qCode_mulCode hp hp' hla, ← qCode_zero m p] at he
  have hz := qCode_inj hp hp' (mulBits_lt hp hp' m a b hla) (Nat.two_pow_pos _) he
  have hmem : mulCode m p a b ∈ products m p xs ys :=
    List.mem_flatMap.mpr ⟨a,ha,List.mem_map.mpr ⟨b,hb,rfl⟩⟩
  have hne := List.all_eq_true.mp hn _ hmem
  change mulCode m p a b = 0 at hz
  simp [hz] at hne

theorem irreducible11 : Irreducible (Modulus 11 2053) :=
  irreducible_from_check (by decide) (by decide) (by decide) mod11_irred_check

theorem irreducible13 : Irreducible (Modulus 13 8219) :=
  irreducible_from_check (by decide) (by decide) (by decide) mod13_irred_check

instance factIrred11 : Fact (Irreducible (Modulus 11 2053)) := ⟨irreducible11⟩
instance factIrred13 : Fact (Irreducible (Modulus 13 8219)) := ⟨irreducible13⟩

theorem native_finrank {m p : Nat} (hp : 2^m≤p) (hp' : p<2^(m+1)) :
    Module.finrank (ZMod 2) (QuotientRing m p) = m := by
  change Module.finrank (ZMod 2) ((Poly) ⧸ Ideal.span {Modulus m p}) = m
  rw [finrank_quotient_span_eq_natDegree]
  exact (polyCode_monic_degree hp hp').2

theorem native_finrank11 : Module.finrank (ZMod 2) (QuotientRing 11 2053)=11 :=
  native_finrank (by decide) (by decide)

theorem native_finrank13 : Module.finrank (ZMod 2) (QuotientRing 13 8219)=13 :=
  native_finrank (by decide) (by decide)

noncomputable def nativeField11 : Field (QuotientRing 11 2053) := inferInstance
noncomputable def nativeField13 : Field (QuotientRing 13 8219) := inferInstance

theorem native11_product_inj {a b c d : Nat}
    (ha : a ∈ nonzeroCombinations A) (hb : b ∈ nonzeroCombinations B11)
    (hc : c ∈ nonzeroCombinations A) (hd : d ∈ nonzeroCombinations B11)
    (he : qCode 11 2053 a * qCode 11 2053 b = qCode 11 2053 c * qCode 11 2053 d) :
    a=c ∧ b=d :=
  native_products_injective (by decide) (by decide) (by decide)
    all11_products_distinct ha hb hc hd he

theorem native13_product_inj {a b c d : Nat}
    (ha : a ∈ nonzeroCombinations A) (hb : b ∈ nonzeroCombinations B13)
    (hc : c ∈ nonzeroCombinations A) (hd : d ∈ nonzeroCombinations B13)
    (he : qCode 13 8219 a * qCode 13 8219 b = qCode 13 8219 c * qCode 13 8219 d) :
    a=c ∧ b=d :=
  native_products_injective (by decide) (by decide) (by decide)
    all13_products_distinct ha hb hc hd he

theorem native11_product_ne_zero {a b : Nat}
    (ha : a ∈ nonzeroCombinations A) (hb : b ∈ nonzeroCombinations B11) :
    qCode 11 2053 a * qCode 11 2053 b ≠ 0 :=
  native_product_nonzero (by decide) (by decide) (by decide) all11_products_nonzero ha hb

theorem native13_product_ne_zero {a b : Nat}
    (ha : a ∈ nonzeroCombinations A) (hb : b ∈ nonzeroCombinations B13) :
    qCode 13 8219 a * qCode 13 8219 b ≠ 0 :=
  native_product_nonzero (by decide) (by decide) (by decide) all13_products_nonzero ha hb

end
end OPL144
