import LovaszBipartiteSharp

namespace LovaszMin.BipartiteFinal
open Classical BipartitePairing BipartiteLower BipartiteSharp BipartiteParity
noncomputable section

/-- When repeated tests are allowed, take d=min(q,t) and repeat exactly
the same verified singleton roots; the test map is surjective. -/
theorem sharp_odd_tests (q t : ℕ) (hq : 0<q) (ht : 0<t) :
    ∃ G : SimpleGraph (Vertices (zeroFin q hq)), ∃ Z : Fin t → Finset (Vertices (zeroFin q hq)),
      NativeBipartite G ∧ (∀ i,(Z i).card≤1) ∧
      (∀ i, ∃ M : G.Subgraph, M.verts = (↑(Z i) : Set _)ᶜ ∧ M.IsMatching) ∧
      (∀ a b,G.Adj a b → ∃ i, ¬∃ M : (nativeRemove G a b).Subgraph,
        M.verts = (↑(Z i) : Set _)ᶜ ∧ M.IsMatching) ∧
      (Finset.univ.filter (fun v=>3≤G.degree v)).card = min (t-2) ((2*q-1-3)/4) := by
  let d := min q t
  have hd : 0<d := by dsimp [d]; omega
  have hdq : d≤q := min_le_left _ _
  have hdt : d≤t := min_le_right _ _
  obtain ⟨G,roots,hinj,hb,ha,hm,hcount⟩ := sharp_distinct_roots q d hq hd hdq
  let f (i : Fin t) : Fin d := ⟨i.val%d,Nat.mod_lt _ hd⟩
  have hsurj : Function.Surjective f := by
    intro x
    refine ⟨⟨x.val,lt_of_lt_of_le x.isLt hdt⟩,Fin.ext ?_⟩
    exact Nat.mod_eq_of_lt x.isLt
  refine ⟨G,fun i=>{roots (f i)},hb,(fun i=>by simp),fun i=>ha (f i),?_,?_⟩
  · intro a b h
    obtain ⟨i,hi⟩ := hm a b h
    obtain ⟨j,hj⟩ := hsurj i
    exact ⟨j,by simpa [hj] using hi⟩
  · rw [hcount]
    by_cases he : t≤q
    · simp [d,min_eq_right he]
    · have hh : q≤t := by omega
      have hhq : (2*q-1-3)/4 ≤ q-2 := by omega
      have hht : (2*q-1-3)/4 ≤ t-2 := by omega
      simp [d,min_eq_left hh,min_eq_right hhq,min_eq_right hht]

def evenGraph (q : ℕ) : SimpleGraph (Fin q ⊕ Fin q) where
  Adj u v := match u,v with
    | .inl a,.inr b => a=b
    | .inr a,.inl b => a=b
    | _,_ => False
  symm := ⟨by intro u v h; cases u <;> cases v <;> first | exact h | exact h.symm⟩
  loopless := ⟨by intro u; cases u <;> exact id⟩

theorem evenGraph_degree_one (q : ℕ) (v : Fin q ⊕ Fin q) :
    (evenGraph q).degree v=1 := by
  classical
  apply (SimpleGraph.degree_eq_one_iff_existsUnique_adj (G := evenGraph q) (v := v)).mpr
  cases v with
  | inl a =>
    refine ⟨Sum.inr a,rfl,?_⟩
    intro w hw
    cases w with
    | inl b => exact False.elim hw
    | inr b => exact congrArg Sum.inr hw.symm
  | inr a =>
    refine ⟨Sum.inl a,rfl,?_⟩
    intro w hw
    cases w with
    | inl b => exact congrArg Sum.inl hw.symm
    | inr b => exact False.elim hw

theorem evenGraph_perfect (q : ℕ) : NativePerfect (evenGraph q) ∅ := by
  refine ⟨(evenGraph q).Adj, (fun _ _ h=>h.symm), (fun a b h=>⟨by simp,by simp,h⟩),?_⟩
  intro v _
  exact (SimpleGraph.degree_eq_one_iff_existsUnique_adj (G := evenGraph q) (v := v)).mp
    (evenGraph_degree_one q v)

theorem evenGraph_minimal (q : ℕ) (a b : Fin q ⊕ Fin q)
    (he : (evenGraph q).Adj a b) :
    ¬NativePerfect (nativeRemove (evenGraph q) a b) ∅ := by
  rintro ⟨P,hP⟩
  obtain ⟨v,hv,_⟩ := hP.2.2 a (by simp)
  have hh := (hP.2.1 _ _ hv).2.2
  obtain ⟨w,hw,huniq⟩ :=
    (SimpleGraph.degree_eq_one_iff_existsUnique_adj (G := evenGraph q) (v := a)).mp
      (evenGraph_degree_one q a)
  have heq : v=b := (huniq v hh.1).trans (huniq b he).symm
  exact hh.2 (Or.inl ⟨rfl,heq⟩)

theorem sharp_even_tests (q t : ℕ) (ht : 0<t) :
    ∃ G : SimpleGraph (Fin q ⊕ Fin q), ∃ Z : Fin t → Finset (Fin q ⊕ Fin q),
      NativeBipartite G ∧ (∀ i,(Z i).card≤1) ∧
      (∀ i, ∃ M : G.Subgraph, M.verts = (↑(Z i) : Set _)ᶜ ∧ M.IsMatching) ∧
      (∀ a b,G.Adj a b → ∃ i, ¬∃ M : (nativeRemove G a b).Subgraph,
        M.verts = (↑(Z i) : Set _)ᶜ ∧ M.IsMatching) ∧
      (Finset.univ.filter (fun v=>3≤G.degree v)).card = 0 := by
  classical
  refine ⟨evenGraph q,fun _=>∅,?_,by simp,?_,?_,?_⟩
  · let c : Fin q ⊕ Fin q → Bool := fun v => match v with | Sum.inl _ => true | Sum.inr _ => false
    refine ⟨c,?_⟩
    intro u v h
    cases u <;> cases v <;> simp_all [c,evenGraph]
  · intro _
    exact (nativePerfect_iff_subgraphMatching _ _).mp (evenGraph_perfect q)
  · intro a b h
    exact ⟨⟨0,ht⟩,fun hp=>evenGraph_minimal q a b h
      ((nativePerfect_iff_subgraphMatching _ _).mpr hp)⟩
  · simp [evenGraph_degree_one]

/-- Exact largest attainable high count on every order n, with t>0
original deletion tests of cardinality at most one. The witness has a
native finite vertex type of cardinal n (isomorphism-invariant statement). -/
def highValues (n t : ℕ) : Set ℕ :=
  {k | ∃ (V : Type) (fv : Fintype V), letI := fv
       ∃ (G : SimpleGraph V) (Z : Fin t → Finset V),
       Fintype.card V=n ∧ NativeBipartite G ∧ (∀i,(Z i).card≤1) ∧
       (∀ i, ∃ M : G.Subgraph, M.verts=(↑(Z i):Set V)ᶜ ∧ M.IsMatching) ∧
       (∀ a b,G.Adj a b→∃ i,¬∃ M : (nativeRemove G a b).Subgraph,
          M.verts=(↑(Z i):Set V)ᶜ ∧ M.IsMatching) ∧
       (Finset.univ.filter (fun v=>3≤G.degree v)).card=k}

theorem all_order_sharp (n t : ℕ) (ht : 0<t) :
    IsGreatest (highValues n t) (if n%2=0 then 0 else min (t-2) ((n-3)/4)) := by
  classical
  let value := if n%2=0 then 0 else min (t-2) ((n-3)/4)
  change IsGreatest (highValues n t) value
  refine ⟨?_,?_⟩
  · by_cases he : n%2=0
    · let q := n/2
      have hn : 2*q=n := by omega
      obtain ⟨G,Z,hb,hZ,ha,hm,hcount⟩ := sharp_even_tests q t ht
      refine ⟨Fin q ⊕ Fin q,inferInstance,G,Z,?_,hb,hZ,ha,hm,?_⟩
      · simp; omega
      · simpa [value,he] using hcount
    · let q := n/2+1
      have hq : 0<q := by dsimp [q]; omega
      have hn : 2*q-1=n := by omega
      obtain ⟨G,Z,hb,hZ,ha,hm,hcount⟩ := sharp_odd_tests q t hq ht
      refine ⟨Vertices (zeroFin q hq),inferInstance,G,Z,?_,hb,hZ,ha,hm,?_⟩
      · have hh := vertices_card (zeroFin q hq)
        rw [Fintype.card_fin,hn] at hh
        have hdec : (instDecidableEqFin q : DecidableEq (Fin q)) = Classical.decEq (Fin q) := Subsingleton.elim _ _
        rw [hdec]
        exact hh
      · simpa [value,he,hn] using hcount
  · rintro k ⟨V,fv,G,Z,hn,hb,hZ,ha,hm,hcount⟩
    let := fv
    have hupper := bipartite_r1_high_bound G Z (⟨0,ht⟩ : Fin t) hb hZ ha hm
    have hku := hcount ▸ hupper
    by_cases he : n%2=0
    · have hz (i : Fin t) : Z i=∅ := Finset.card_eq_zero.mp (by
        rw [small_test_parity G (Z i) (hZ i) (ha i),hn,he])
      have hu : (Finset.univ.biUnion Z).card=0 := by
        apply Finset.card_eq_zero.mpr
        ext v
        constructor
        · intro hv
          obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hv
          simp [hz i] at hi
        · intro hv
          exact False.elim (Finset.notMem_empty v hv)
      simp [value,he,hu] at hku ⊢
      exact hku
    · have h1 : n%2=1 := by omega
      have hz (i : Fin t) : (Z i).card=1 := by rw [small_test_parity G (Z i) (hZ i) (ha i),hn,h1]
      have hc : (Finset.univ.biUnion Z).card≤t := by
        have hh := Finset.card_biUnion_le (s := (Finset.univ : Finset (Fin t))) (t := Z)
        simpa [hz] using hh
      have hkv : k≤ min (t-2) ((n-3)/4) := by
        rw [hn] at hku
        exact le_min (by have := hku.trans (min_le_left _ _); omega) (hku.trans (min_le_right _ _))
      simpa [value,he] using hkv

#print axioms sharp_odd_tests
#print axioms sharp_even_tests
#print axioms all_order_sharp
end
end LovaszMin.BipartiteFinal
