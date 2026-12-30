import P058BipartiteCounts

namespace P058

/-- Endpoints use the first p vertices of each side. Pair consecutive vertices on
    each side, with one across-side pair only when p is odd. -/
def bipairMap (m p : ℕ) (hp : p ≤ m) (x : Fin p × Bool) : Bool × Fin m :=
    if h : x.1.val < p/2 then
      (false, ⟨2*x.1.val+(if x.2 then 1 else 0), by
        cases x.2 <;> simp <;> omega⟩)
    else if h' : x.1.val < 2*(p/2) then
      (true, ⟨2*(x.1.val-p/2)+(if x.2 then 1 else 0), by
        cases x.2 <;> simp <;> omega⟩)
    else (x.2, ⟨2*(p/2), by have hh := x.1.isLt; omega⟩)
def bipair (m p : ℕ) (hp : p ≤ m) : Fin p × Bool ↪ Bool × Fin m where
  toFun := bipairMap m p hp
  inj' := by
    rintro ⟨i,b⟩ ⟨j,d⟩ h
    have hc := congrArg Prod.fst h
    have hv := congrArg (fun v : Bool × Fin m => v.2.val) h
    dsimp only [bipairMap] at hc hv
    have hi := i.isLt
    have hj := j.isLt
    by_cases hi0 : i.val < p/2 <;> by_cases hi1 : i.val < 2*(p/2) <;>
      by_cases hj0 : j.val < p/2 <;> by_cases hj1 : j.val < 2*(p/2) <;>
      cases b <;> cases d <;>
      simp [hi0,hi1,hj0,hj1] at hc hv <;> (try omega) <;>
      exact Prod.ext (Fin.ext (by change i.val = j.val; omega)) rfl

theorem bipair_col (m p : ℕ) (hp : p ≤ m) (i : Fin p) (b : Bool) :
    ((bipair m p hp) (i,b)).1 =
      if i.val < p/2 then false else if i.val < 2*(p/2) then true else b := by
  change (bipairMap m p hp (i,b)).1 = _
  by_cases h0 : i.val < p/2 <;> by_cases h1 : i.val < 2*(p/2) <;>
    simp [bipairMap,h0,h1]

theorem bipair_row (m p : ℕ) (hp : p ≤ m) (i : Fin p) (b : Bool) :
    ((bipair m p hp) (i,b)).2.val =
      if i.val < p/2 then 2*i.val+(if b then 1 else 0)
      else if i.val < 2*(p/2) then 2*(i.val-p/2)+(if b then 1 else 0)
      else 2*(p/2) := by
  change (bipairMap m p hp (i,b)).2.val = _
  by_cases h0 : i.val < p/2 <;> by_cases h1 : i.val < 2*(p/2) <;>
    simp [bipairMap,h0,h1]

theorem bipair_prefix (m p : ℕ) (hp : p ≤ m) (i : Fin p × Bool) :
    ((bipair m p hp) i).2.val < p := by
  rcases i with ⟨i,b⟩
  rw [bipair_row]
  have hi := i.isLt
  by_cases h0 : i.val < p/2 <;> by_cases h1 : i.val < 2*(p/2) <;>
    cases b <;> simp [h0,h1] <;> omega

theorem bipair_balanced (m p : ℕ) (hp : p ≤ m) :
    BalancedEnds (bipair m p hp) := by
  classical
  let E := bipair m p hp
  let c : Bool × Fin m → Bool := Prod.fst
  have he : ∀ k : Bool, colorCard c k (ends E) ≤ p := by
    intro k
    let f : Fin p → Bool × Fin m :=
      fun j => (k, ⟨j.val, j.isLt.trans_le hp⟩)
    have hf : Function.Injective f := by
      intro i j h
      exact Fin.ext (congrArg (fun v : Bool × Fin m => v.2.val) h)
    have hs : (ends E).filter (fun v => c v = k) ⊆ Finset.univ.image f := by
      intro v hv
      obtain ⟨x, -, he⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hv).1
      have hvp : v.2.val < p := he ▸ bipair_prefix m p hp x
      have hk := (Finset.mem_filter.mp hv).2
      refine Finset.mem_image.mpr ⟨⟨v.2.val,hvp⟩, Finset.mem_univ _, ?_⟩
      exact Prod.ext hk.symm (Fin.ext rfl)
    have h := Finset.card_le_card hs
    rw [Finset.card_image_of_injective _ hf] at h
    simpa [colorCard] using h
  have ht := color_complement_card c (ends E) false
  have hbool : (ends E).filter (fun v => c v ≠ false) =
      (ends E).filter (fun v => c v = true) := by
    ext v
    cases h : c v <;> simp [h]
  rw [hbool] at ht
  change colorCard c false (ends E) + colorCard c true (ends E) = (ends E).card at ht
  have hcard : (ends E).card = 2*p := by simpa using ends_card E
  have h0 := he false
  have h1 := he true
  intro k
  cases k <;> change colorCard c _ (ends E) = p <;> omega

theorem bipair_same_count (m p : ℕ) (hp : p ≤ m) :
    2*(p/2) ≤ Fintype.card (Demand (Prod.fst : Bool × Fin m → Bool) (bipair m p hp)) := by
  classical
  let E := bipair m p hp
  let g : Fin (2*(p/2)) → Fin p := fun i => ⟨i.val, by have hh := i.isLt; omega⟩
  have hs : ∀ i : Fin (2*(p/2)), (start E (g i)).1 = (finish E (g i)).1 := by
    intro i
    have hi := i.isLt
    change ((bipair m p hp) (g i,false)).1 = ((bipair m p hp) (g i,true)).1
    rw [bipair_col,bipair_col]
    change (if i.val < p/2 then false else if i.val < 2*(p/2) then true else false) =
      (if i.val < p/2 then false else if i.val < 2*(p/2) then true else true)
    by_cases h : i.val < p/2 <;> simp [h,hi]
  let f : Fin (2*(p/2)) → Demand (Prod.fst : Bool × Fin m → Bool) E :=
    fun i => ⟨g i, hs i⟩
  have hf : Function.Injective f := by
    intro i j hij
    apply Fin.ext
    exact congrArg (fun z : Fin p => z.val) (congrArg Subtype.val hij)
  simpa using Fintype.card_le_of_injective f hf

/-- The chosen pairing has balanced endpoints and violates the total connector
    constraint exactly above floor((2m+1)/3). -/
theorem bipartite_balanced_counterexample (m p : ℕ) (hp : p ≤ m)
    (hcut : 2*m+1 < 3*p) :
    ∃ e : Fin p × Bool ↪ Bool × Fin m, BalancedEnds e ∧ ¬ Cover Prod.fst e := by
  refine ⟨bipair m p hp, bipair_balanced m p hp, ?_⟩
  intro h
  have hd := bipair_same_count m p hp
  have hf := (necessary Prod.fst (bipair m p hp) h).1
  have hu : (unused (bipair m p hp)).card = 2*m - 2*p := by
    simpa using unused_card (bipair m p hp)
  omega

theorem bipartite_balanced_cutoff (m p : ℕ) (hpos : 0 < p) (hp : p ≤ m) :
    (∀ e : Fin p × Bool ↪ Bool × Fin m, BalancedEnds e → Cover Prod.fst e) ↔
      3*p ≤ 2*m+1 := by
  constructor
  · intro h
    by_contra hf
    obtain ⟨e,hb,hn⟩ := bipartite_balanced_counterexample m p hp (by omega)
    exact hn (h e hb)
  · intro h e hb
    exact bipartite_balanced_sufficient m p hpos h e hb

/-- By contrast, when EVERY pair is across the two sides (Theorem 2.2
    admissibility), every feasible number p of pairs has a cover. -/
theorem bipartite_cross_sufficient (m p : ℕ) (hpos : 0 < p)
    (e : Fin p × Bool ↪ Bool × Fin m)
    (hcross : ∀ i, (start e i).1 ≠ (finish e i).1) :
    Cover Prod.fst e := by
  classical
  letI : Nonempty (Fin p) := ⟨⟨0,hpos⟩⟩
  let c : Bool × Fin m → Bool := Prod.fst
  letI : IsEmpty (Demand c e) := ⟨fun i => hcross i.1 i.2⟩
  apply sufficient c e
  refine ⟨by simp, by intro k; simp, ?_⟩
  intro k
  have he : endpointCount c (start e) (finish e) k = p := by
    unfold endpointCount
    have h : ∀ i : Fin p, indicator c k (start e i) + indicator c k (finish e i) = 1 := by
      intro i
      apply edge_indicator_eq c k (hcross i)
      have hne := hcross i
      cases h1 : (start e i).1 <;> cases h2 : (finish e i).1 <;>
        cases k <;> simp_all [c]
    simp [h]
  rw [he,bipartite_colorCard m k]
  simp

end P058
