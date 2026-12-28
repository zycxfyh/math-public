import LovaszBipartiteUpper

namespace LovaszMin.BipartiteRankMin
open Classical Relation BipartiteFlip BipartitePairing BipartiteStructure
noncomputable section

theorem ranked_compatible_refl {A : Type*} [Finite A] (T : A → A → Prop)
    (rank : A → Nat) (hRank : ∀ u v, T u v → rank u < rank v)
    (r : A) (e : Away r ≃ Away r) (he : Compatible T e) :
    ∀ a, e a = a := by
  classical
  let : Fintype (Away r) := Fintype.ofFinite _
  intro a
  by_contra hn
  let S := Finset.univ.filter (fun a : Away r => e a ≠ a)
  have hnon : S.Nonempty := ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩⟩
  obtain ⟨u,hu,hmax⟩ := Finset.exists_max_image S (fun v => rank v.val) hnon
  have hun := (Finset.mem_filter.mp hu).2
  have hvn : e (e u) ≠ e u := fun hv => hun (e.injective hv)
  have hv : e u ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hvn⟩
  rcases he u with hh | hh
  · exact hun (Subtype.ext hh)
  · exact (Nat.not_lt_of_ge (hmax (e u) hv)) (hRank _ _ hh)

/-- A reachable nonroot's parent must occur in any restricted arc relation
that still reaches it. -/
theorem restricted_parent {A : Type*} {T U : A → A → Prop} {r u v : A}
    (hU : U ≤ T) (hroot : ∀ a, ¬T a r)
    (hpar : ∀ a b w, T a w → T b w → a = b)
    (h : T u v) (hv : ReflTransGen U r v) :
    ReflTransGen U r u ∧ U u v := by
  rcases (Relation.ReflTransGen.cases_tail_iff U r v).mp hv with he | ⟨a,ha,he⟩
  · exact False.elim (hroot u (he ▸ h))
  · have hh := hpar a u v (hU _ _ he) h
    exact ⟨hh ▸ ha, hh ▸ he⟩

theorem restricted_ancestor {A : Type*} {T U : A → A → Prop} {r v s : A}
    (hU : U ≤ T) (hroot : ∀ a, ¬T a r)
    (hpar : ∀ a b w, T a w → T b w → a = b)
    (h : ReflTransGen T v s) (hs : ReflTransGen U r s) : ReflTransGen U r v := by
  induction h with
  | refl => exact hs
  | tail _ he ih => exact ih (restricted_parent hU hroot hpar he hs).1

theorem ranked_reaches_leaf {A : Type*} [Fintype A] (T : A → A → Prop)
    (rank : A → Nat) (hRank : ∀ u v, T u v → rank u < rank v) (v : A) :
    ∃ s, ReflTransGen T v s ∧ ∀ u, ¬T s u := by
  classical
  let S := Finset.univ.filter (ReflTransGen T v)
  have hnon : S.Nonempty := ⟨v,Finset.mem_filter.mpr ⟨Finset.mem_univ _,.refl⟩⟩
  obtain ⟨s,hs,hsmax⟩ := Finset.exists_max_image S rank hnon
  have hvs := (Finset.mem_filter.mp hs).2
  refine ⟨s,hvs, ?_⟩
  intro u hu
  have hmem : u ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hvs.tail hu⟩
  exact (Nat.not_lt_of_ge (hsmax u hmem)) (hRank _ _ hu)

theorem selected_cross {V : Type*} {c : V → Bool} {r : Left c}
    (e0 : Away r ≃ Right c) (T : Left c → Left c → Prop) :
    ∀ u v, (selectGraph c r e0 T).Adj u v → c u ≠ c v := by
  rintro u v ⟨a,b,h,_⟩
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [a.property,b.property]

theorem compressed_compatible {V : Type*} {c : V → Bool} {r s : Left c}
    (e0 : Away r ≃ Right c) (T : Left c → Left c → Prop)
    {H : SimpleGraph V} (hH : H ≤ selectGraph c r e0 T)
    {P : V → V → Prop} (h : NativePairing H {s.val} P) :
    let es := rootEquiv (fun _ _ he => selected_cross e0 T _ _ (hH he)) s h
    Compatible T (es.trans e0.symm) := by
  intro es u
  have hAdj := hH (rootEquiv_adj (fun _ _ he => selected_cross e0 T _ _ (hH he)) s h u)
  have hh := (select_adj_iff e0 T u.val (es u)).mp hAdj
  exact hh.imp Eq.symm id

/-- A ranked parent expansion is edge minimal when every arc has a marked
descendant and the reference root itself is among the tests. This is a
native converse, with no uniqueness oracle or enumeration. -/
theorem expansion_minimal {V I : Type*} [Finite V] {c : V → Bool} {r : Left c}
    (e0 : Away r ≃ Right c) (T : Left c → Left c → Prop)
    (rank : Left c → Nat) (hRank : ∀ u v, T u v → rank u < rank v)
    (hroot : ∀ u, ¬T u r) (hpar : ∀ u v w, T u w → T v w → u = v)
    (roots : I → Left c) (i0 : I) (hr0 : roots i0 = r)
    (hcover : ∀ u v, T u v → ∃ i, ReflTransGen T v (roots i)) :
    ∀ a b, (selectGraph c r e0 T).Adj a b →
      ∃ i, ¬NativePerfect (nativeRemove (selectGraph c r e0 T) a b) {(roots i).val} := by
  let : Finite (Left c) := Finite.of_injective (fun x : Left c => x.val) Subtype.val_injective
  let G := selectGraph c r e0 T
  have forward (a : Left c) (b : Right c) (hab : G.Adj a.val b.val) :
      ∃ i, ¬NativePerfect (nativeRemove G a.val b.val) {(roots i).val} := by
    let H := nativeRemove G a.val b.val
    have hH : H ≤ G := fun _ _ h => h.1
    have hno : ¬H.Adj a.val b.val := fun h => h.2 (Or.inl ⟨rfl,rfl⟩)
    have he := (select_adj_iff e0 T a b).mp hab
    let v := (e0.symm b).val
    rcases he with he | he
    · refine ⟨i0, ?_⟩
      rw [hr0]
      rintro ⟨P,hP⟩
      let es := rootEquiv (fun _ _ h => selected_cross e0 T _ _ (hH h)) r hP
      let f := es.trans e0.symm
      have hc : Compatible T f := compressed_compatible e0 T hH hP
      have hx := ranked_compatible_refl T rank hRank r f hc (e0.symm b)
      have hEq : es (e0.symm b) = b := by
        apply e0.symm.injective
        exact hx
      have hh := rootEquiv_adj (fun _ _ h => selected_cross e0 T _ _ (hH h)) r hP (e0.symm b)
      change H.Adj v.val (es (e0.symm b)).val at hh
      change a = v at he
      rw [hEq,←he] at hh
      exact hno hh
    · obtain ⟨i,hi⟩ := hcover a v he
      refine ⟨i, ?_⟩
      rintro ⟨P,hP⟩
      let es := rootEquiv (fun _ _ h => selected_cross e0 T _ _ (hH h)) (roots i) hP
      let f := es.trans e0.symm
      let U (x y : Left c) := T x y ∧ ¬(x = a ∧ y = v)
      have hf : Compatible U f := by
        intro u
        have hc := compressed_compatible e0 T hH hP u
        rcases hc with h | h
        · exact Or.inl h
        · refine Or.inr ⟨h,?_⟩
          rintro ⟨h1,h2⟩
          have hEq : es u = b := by
            apply e0.symm.injective
            exact Subtype.ext h2
          have hh := rootEquiv_adj (fun _ _ h => selected_cross e0 T _ _ (hH h)) (roots i) hP u
          change H.Adj u.val.val (es u).val at hh
          rw [hEq,h1] at hh
          exact hno hh
      have hr := BipartiteReach.reach_of_complement_injection U r (roots i) f f.injective hf
      have hU : U ≤ T := fun _ _ h => h.1
      have hv := restricted_ancestor hU hroot hpar hi hr
      have hArc := (restricted_parent hU hroot hpar he hv).2
      exact hArc.2 ⟨rfl,rfl⟩
  intro a b h
  have hcopy := h
  obtain ⟨u,v,hh,_⟩ := hcopy
  rcases hh with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact forward u v h
  · obtain ⟨i,hi⟩ := forward u v h.symm
    refine ⟨i,?_⟩
    intro hp
    apply hi
    apply nativePerfect_mono ?_ hp
    intro a b h
    exact ⟨h.1,fun he => h.2 he.symm⟩

#print axioms ranked_compatible_refl
#print axioms ranked_reaches_leaf
#print axioms expansion_minimal
end
end LovaszMin.BipartiteRankMin
