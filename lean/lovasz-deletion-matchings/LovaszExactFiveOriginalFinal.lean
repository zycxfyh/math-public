import LovaszExactFiveIsoFinal
namespace LovaszMin.ExactFiveGrowth
open Classical BasisCatalog FourSmallGeneral FourGenericContractionGeometry
  ThirteenDistinctCandidate
noncomputable section

theorem native_original_exact_three {V:Type*} [Fintype V] (G:SimpleGraph V) (Z:Fin 4→Finset V)
    (hn:Fintype.card V=13) (hZ:∀ i,(Z i).card≤1)
    (ha:∀ i,∃ M:G.Subgraph,M.verts=(↑(Z i):Set V)ᶜ∧M.IsMatching)
    (hm:∀ a b,G.Adj a b→∃ i,¬∃ M:(nativeRemove G a b).Subgraph,
      M.verts=(↑(Z i):Set V)ᶜ∧M.IsMatching)
    (hh:4<(Finset.univ.filter fun v=>3≤G.degree v).card) :
    ∃ k:Fin 3, (∃ (p:Fin 4≃Fin 4) (f:G ≃g decode (graphAt k)),
        ∀ i,(Z i).image f={rootAt k (p i)}) ∧
      ∀ j:Fin 3,Nonempty (G ≃g decode (graphAt j))→j=k := by
  let e:V≃Fin 13 := (Fintype.equivFin V).trans (finCongr hn)
  let g := encode e G
  let ds : Fin 4→Option (Fin 13) := fun i=>Classical.choose (smallDeletion e (Z i) (hZ i))
  have hd (i:Fin 4) (v:V) : v∈Z i ↔ ds i=some (e v) :=
    Classical.choose_spec (smallDeletion e (Z i) (hZ i)) v
  have hag : AdmissibleT g ds := fun i=>
    (pairing_transport e G (Z i) (ds i) (hd i)).mp
      ((nativePerfect_iff_subgraphMatching _ _).mpr (ha i))
  have hmg : MinimalT g ds := by
    intro a b he
    obtain ⟨i,hi⟩:=hm (e.symm a) (e.symm b) ((encode_adj e G a b).mp he)
    refine ⟨i,fun hp=>hi ((nativePerfect_iff_subgraphMatching _ _).mp
      ((pairing_transport e (nativeRemove G (e.symm a) (e.symm b)) (Z i) (ds i) (hd i)).mpr
        (by simpa [g,encode_remove] using hp)))⟩
  obtain ⟨q,hq⟩:=singleton_tests (by decide:13%2=1) hag
  have hds : ds=marksQ q := funext hq
  have hupper := DenseColour.native_high_at_most_five13 G Z hn hZ ha hm
  have hcard := congrArg Finset.card (native_encode_counts e G (e.symm∘q)).2
  rw [Finset.card_map] at hcard
  have hh5 : (High g).card=5 := by change _=(High g).card at hcard;omega
  rw [hds] at hag hmg
  obtain ⟨k,p,f,hf⟩ := all_three_labelled g q hag hmg hh5
  let E:G ≃g decode g := ⟨e,by
    intro a b
    change (encode e G).adj (e a) (e b)=true ↔ _
    simp [encode_adj]⟩
  let F := E.trans f
  refine ⟨k,⟨p,F,?_⟩,?_⟩
  · intro i
    ext x
    constructor
    · intro hx
      obtain ⟨v,hv,he⟩:=Finset.mem_image.mp hx
      have hvq := (hd i v).mp hv
      rw [hq i] at hvq
      have h : q i=e v := Option.some.inj hvq
      exact Finset.mem_singleton.mpr (he.symm.trans (by
        change f (e v)=rootAt k (p i)
        rw [←h,hf]))
    · intro hx
      have he:x=rootAt k (p i):=Finset.mem_singleton.mp hx
      let v:=e.symm (q i)
      have hv:v∈Z i := (hd i v).mpr (by rw [hq i];simp [v])
      exact Finset.mem_image.mpr ⟨v,hv,by change f (e v)=x;rw [he];simp [v,hf]⟩
  · intro j hj
    by_contra hne
    obtain ⟨J⟩:=hj
    exact pairwise_noniso j k hne ⟨J.symm.trans F⟩

/-- Exact plain-graph classification of minimum counterexamples.
The three witnesses are all genuine original non-bipartite matching
counterexamples, and every native original order-13 counterexample
is isomorphic to exactly one, even allowing repeated/empty tests in
the hypotheses. Root sets are also preserved up to a permutation. -/
theorem three_classes_of_minimum_counterexamples :
    (∀ k:Fin 3,NativeWitness (decode (graphAt k))) ∧
    (∀ G:SimpleGraph (Fin 13),NativeWitness G →
      ∃! k:Fin 3,Nonempty (G ≃g decode (graphAt k))) ∧
    (∀ i j:Fin 3,i≠j→¬Nonempty (decode (graphAt i)≃g decode (graphAt j))) ∧
    IsLeast {n:Nat|ElevenFinal.CounterexampleAt n} 13 := by
  refine ⟨native_witness,?_,pairwise_noniso,ElevenFinal.minimum_counterexample_order⟩
  intro G hg
  obtain ⟨Z,hZ,ha,hm,_,hh⟩:=hg
  obtain ⟨k,⟨p,e,he⟩,hu⟩:=native_original_exact_three G Z (by simp) hZ ha hm hh
  exact ⟨k,⟨e⟩,hu⟩

#print axioms native_original_exact_three
#print axioms three_classes_of_minimum_counterexamples
end
end LovaszMin.ExactFiveGrowth
