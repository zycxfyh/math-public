import P058BalancedCounts

namespace P058

/-- Pure finite-cardinality injection, requiring no additional matching theorem. -/
noncomputable def finiteEmbed (A B : Type*) [Fintype A] [Fintype B]
    (h : Fintype.card A ≤ Fintype.card B) : A ↪ B where
  toFun a := (Fintype.equivFin B).symm
    ⟨(Fintype.equivFin A a).val, (Fintype.equivFin A a).isLt.trans_le h⟩
  inj' := by
    intro a b hab
    apply (Fintype.equivFin A).injective
    apply Fin.ext
    exact congrArg (fun z : Fin (Fintype.card B) => z.val) ((Fintype.equivFin B).symm.injective hab)

/-- Extend any partial pairing to a larger prescribed number of distinct pairs
    by selecting from vertices not already used as endpoints. -/
theorem extend_pairs {V I J : Type*} [Fintype V] [Fintype I] [Fintype J]
    [DecidableEq V] [DecidableEq I] [DecidableEq J]
    (e : I × Bool ↪ V)
    (h : 2*(Fintype.card I + Fintype.card J) ≤ Fintype.card V) :
    ∃ E : (I ⊕ J) × Bool ↪ V, ∀ i b, E (Sum.inl i,b) = e (i,b) := by
  classical
  have h' : Fintype.card (J × Bool) ≤ Fintype.card ↥(unused e) := by
    have hu := unused_card e
    simpa [hu, Nat.mul_comm] using (show 2*Fintype.card J ≤
      Fintype.card V - 2*Fintype.card I from by omega)
  let f := finiteEmbed (J × Bool) ↥(unused e) h'
  let E : (I ⊕ J) × Bool ↪ V :=
    { toFun := fun x => match x.1 with
        | Sum.inl i => e (i,x.2)
        | Sum.inr j => (f (j,x.2)).1
      inj' := by
        rintro ⟨i,b⟩ ⟨j,d⟩ he
        cases i with
        | inl i =>
          cases j with
          | inl j =>
            have hh : (i,b) = (j,d) := e.injective he
            exact Prod.ext (congrArg Sum.inl (congrArg Prod.fst hh)) (congrArg (fun z : I × Bool => z.2) hh)
          | inr j =>
            exact False.elim (unused_ne_end e (f (j,d)).2 i b he.symm)
        | inr i =>
          cases j with
          | inl j =>
            exact False.elim (unused_ne_end e (f (i,b)).2 j d he)
          | inr j =>
            have hh : (i,b) = (j,d) := f.injective (Subtype.ext he)
            exact Prod.ext (congrArg Sum.inr (congrArg Prod.fst hh)) (congrArg (fun z : J × Bool => z.2) hh) }
  exact ⟨E, fun i b => rfl⟩

/-- All within-part consecutive pairs, including odd part sizes.
    The unused last vertex of an odd-sized part is not an endpoint. -/
def canonical_pairs (t m : ℕ) :
    ((Fin t × Fin (m/2)) × Bool) ↪ (Fin t × Fin m) where
  toFun x := (x.1.1, ⟨2*x.1.2.val + (if x.2 then 1 else 0), by
    have h := x.1.2.isLt
    cases x.2 <;> simp <;> omega⟩)
  inj' := by
    rintro ⟨⟨i,j⟩,b⟩ ⟨⟨k,l⟩,d⟩ h
    have hi : i = k := congrArg Prod.fst h
    have hv := congrArg (fun v : Fin t × Fin m => v.2.val) h
    change 2*j.val + (if b then 1 else 0) =
      2*l.val + (if d then 1 else 0) at hv
    cases b <;> cases d <;> simp at hv <;> (try omega) <;>
      exact Prod.ext (Prod.ext hi (Fin.ext (by omega))) rfl

/-- Exact negative half: above n/3, choose sufficiently many same-part pairs,
    extend to p pairs, and violate the total connector bound. -/
theorem balanced_counterexample (t m p : ℕ)
    (hm : 2 ≤ m) (hfeas : 2*p ≤ t*m) (hcut : t*m < 3*p) :
    ∃ E : Fin p × Bool ↪ Fin t × Fin m, ¬ Cover Prod.fst E := by
  classical
  let q := min p (t*(m/2))
  have hq : q ≤ p := min_le_left _ _
  have hqcap : q ≤ t*(m/2) := min_le_right _ _
  have hlarge : t*m - 2*p < q := balanced_large_counts t m p hm hfeas hcut
  let g := finiteEmbed (Fin q) (Fin t × Fin (m/2)) (by simpa using hqcap)
  let e : Fin q × Bool ↪ Fin t × Fin m :=
    { toFun := fun x => canonical_pairs t m (g x.1,x.2)
      inj' := by
        intro x y h
        have hh := (canonical_pairs t m).injective h
        exact Prod.ext (g.injective (congrArg Prod.fst hh)) (congrArg (fun z : (Fin t × Fin (m/2)) × Bool => z.2) hh) }
  have hcard : 2*(Fintype.card (Fin q) + Fintype.card (Fin (p-q))) ≤
      Fintype.card (Fin t × Fin m) := by
    simp only [Fintype.card_fin, Fintype.card_prod]
    omega
  obtain ⟨E0,hE0⟩ := extend_pairs (J := Fin (p-q)) e hcard
  let k : Fin p ≃ Fin q ⊕ Fin (p-q) := Fintype.equivOfCardEq (by
    simp only [Fintype.card_fin, Fintype.card_sum]
    omega)
  let E : Fin p × Bool ↪ Fin t × Fin m :=
    { toFun := fun x => E0 (k x.1,x.2)
      inj' := by
        intro x y h
        have hh := E0.injective h
        exact Prod.ext (k.injective (congrArg Prod.fst hh)) (congrArg (fun z : (Fin q ⊕ Fin (p-q)) × Bool => z.2) hh) }
  refine ⟨E, ?_⟩
  intro hc
  have hsame : ∀ i : Fin q, (start E (k.symm (Sum.inl i))).1 =
      (finish E (k.symm (Sum.inl i))).1 := by
    intro i
    have hs : E (k.symm (Sum.inl i),false) = e (i,false) := by
      change E0 (k (k.symm (Sum.inl i)),false) = _
      rw [Equiv.apply_symm_apply, hE0]
    have ht : E (k.symm (Sum.inl i),true) = e (i,true) := by
      change E0 (k (k.symm (Sum.inl i)),true) = _
      rw [Equiv.apply_symm_apply, hE0]
    change (E (k.symm (Sum.inl i),false)).1 = (E (k.symm (Sum.inl i),true)).1
    rw [hs,ht]
    rfl
  let f : Fin q → Demand (Prod.fst : Fin t × Fin m → Fin t) E :=
    fun i => ⟨k.symm (Sum.inl i), hsame i⟩
  have hf : Function.Injective f := by
    intro i j hij
    exact Sum.inl.inj (k.symm.injective (congrArg Subtype.val hij))
  have hd : q ≤ Fintype.card (Demand (Prod.fst : Fin t × Fin m → Fin t) E) := by
    simpa using Fintype.card_le_of_injective f hf
  have hu : (unused E).card = t*m - 2*p := by
    simpa using unused_card E
  have hn := (necessary Prod.fst E hc).1
  omega

/-- Exact finite threshold for every disjoint endpoint pairing.
    Positive pair count, feasible endpoints and nontrivial equal parts are explicit. -/
theorem balanced_cutoff (t m p : ℕ) (ht : 3 ≤ t) (hm : 2 ≤ m)
    (hpos : 0 < p) (hfeas : 2*p ≤ t*m) :
    (∀ e : Fin p × Bool ↪ Fin t × Fin m, Cover Prod.fst e) ↔ 3*p ≤ t*m := by
  constructor
  · intro h
    by_contra hh
    obtain ⟨e,he⟩ := balanced_counterexample t m p hm hfeas (by omega)
    exact he (h e)
  · intro h e
    exact balanced_sufficient t m p ht hpos h e

end P058
