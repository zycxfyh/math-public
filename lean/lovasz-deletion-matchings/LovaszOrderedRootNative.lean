import LovaszOrderedRootRepresentatives
namespace LovaszMin.OrderedRoot
open Classical ExactFiveGrowth FourSmallGeneral FourGenericContractionGeometry
  FourGenericContractionDegree BasisCatalog ThirteenDistinctCandidate
noncomputable section

/-- Native original matching semantics with the four deletion sets
kept as ordered data; no singleton/distinctness assumption is imposed. -/
structure NativeOrdered where
  G:SimpleGraph (Fin 13)
  Z:Fin 4→Finset (Fin 13)
  small:∀ i,(Z i).card≤1
  valid:∀ i,∃ M:G.Subgraph,M.verts=(↑(Z i):Set (Fin 13))ᶜ∧M.IsMatching
  minimal:∀ a b,G.Adj a b→∃ i,¬∃ M:(nativeRemove G a b).Subgraph,
      M.verts=(↑(Z i):Set (Fin 13))ᶜ∧M.IsMatching
  nonbip:¬NativeBipartite G
  high:4<(Finset.univ.filter fun v=>3≤G.degree v).card

def NativeIso (X Y:NativeOrdered) : Prop :=
  ∃ f:X.G ≃g Y.G,∀ i,(X.Z i).image f=Y.Z i

def nativeSetoid : Setoid NativeOrdered where
  r := NativeIso
  iseqv := ⟨by
    intro X
    refine ⟨⟨Equiv.refl _,by intro a b;exact Iff.rfl⟩,?_⟩
    intro i
    change (X.Z i).image id=X.Z i
    simp,
    by
      intro X Y
      rintro ⟨f,hf⟩
      refine ⟨f.symm,?_⟩
      intro i
      rw [←hf,Finset.image_image]
      simp,
    by
      intro X Y Z
      rintro ⟨f,hf⟩ ⟨g,hg⟩
      refine ⟨f.trans g,?_⟩
      intro i
      change (X.Z i).image (g∘f)=Z.Z i
      rw [←Finset.image_image,hf,hg]⟩

def nativeFromOrdered (g:Graph 13) (q:Fin 4→Fin 13) (h:OrderedWitness g q) : NativeOrdered := by
  let G := decode g
  let Z := fun i:Fin 4=>({q i}:Finset (Fin 13))
  let e := Equiv.refl (Fin 13)
  have hd (i:Fin 4) (v:Fin 13) : v∈Z i ↔ marksQ q i=some (e v) := by
    simp [Z,marksQ,e,eq_comm]
  have he : encode e G=g := encode_decode _
  refine ⟨G,Z,fun i=>by simp [Z],?_,?_,?_,?_⟩
  · intro i
    apply (nativePerfect_iff_subgraphMatching _ _).mp
    apply (pairing_transport e G (Z i) _ (hd i)).mpr
    rw [he];exact h.1 i
  · intro a b hab
    have H:g.adj a b=true:=by rw [←he];exact (encode_adj e G a b).mpr hab
    obtain ⟨i,hi⟩:=h.2.1 a b H
    refine ⟨i,fun hp=>hi ?_⟩
    have HT:=(pairing_transport e (nativeRemove G a b) (Z i) _ (hd i)).mp
      ((nativePerfect_iff_subgraphMatching _ _).mpr hp)
    rw [encode_remove,he] at HT
    exact HT
  · intro hb
    exact h.2.2.1 (by simpa [he] using (bipartite_transport e G).mp hb)
  · have hc:(Finset.univ.filter fun v=>3≤G.degree v).card=(High g).card:=by
      congr 1;ext v;simp [G,High,←degree_decode_generic]
    rw [hc,h.2.2.2];decide

def nativeRep (k:Fin 3) (p:P) : NativeOrdered :=
  nativeFromOrdered (repGraph k) (repRoot k∘p) (ordered_reps_witness k p)

theorem native_rep_iso_iff (i j:Fin 3) (p r:P) :
    NativeIso (nativeRep i p) (nativeRep j r) ↔ encodeClass i p=encodeClass j r := by
  rw [←represented_iso_iff]
  constructor
  · rintro ⟨f,hf⟩
    change decode (repGraph i) ≃g decode (repGraph j) at f
    refine ⟨f,?_⟩
    intro i'
    have h:=hf i'
    change ({repRoot i (p i')}:Finset (Fin 13)).image f={repRoot j (r i')} at h
    change f (repRoot i (p i'))=repRoot j (r i')
    rw [Finset.image_singleton,Finset.singleton_inj] at h
    exact h
  · rintro ⟨f,hf⟩
    refine ⟨f,?_⟩
    intro i'
    change ({repRoot i (p i')}:Finset (Fin 13)).image f={repRoot j (r i')}
    simpa using hf i'

/-- Cover arbitrary native finite underlying type and the original
four ordered cardinality-at-most-one sets, retaining each index. -/
theorem native_ordered_cover {V:Type*}[Fintype V] (G:SimpleGraph V) (Z:Fin 4→Finset V)
    (hn:Fintype.card V=13) (hZ:∀ i,(Z i).card≤1)
    (ha:∀ i,∃ M:G.Subgraph,M.verts=(↑(Z i):Set V)ᶜ∧M.IsMatching)
    (hm:∀ a b,G.Adj a b→∃ i,¬∃ M:(nativeRemove G a b).Subgraph,
      M.verts=(↑(Z i):Set V)ᶜ∧M.IsMatching)
    (hh:4<(Finset.univ.filter fun v=>3≤G.degree v).card) :
    ∃ (k:Fin 3) (p:P) (f:G ≃g decode (repGraph k)),
      ∀ i,(Z i).image f={repRoot k (p i)} := by
  obtain ⟨j,⟨p,f,hf⟩,_⟩ := native_original_exact_three G Z hn hZ ha hm hh
  let k:=index j
  have hj:concreteIndex k=j := (Equiv.ofBijective index ⟨index_inj,Finite.surjective_of_injective index_inj⟩).symm_apply_apply j
  have hG:repGraph k=graphAt j := by simp [repGraph,hj]
  have hR:repRoot k=rootAt j∘rootPerm j := by simp [repRoot,hj]
  let E : decode (graphAt j) ≃g decode (repGraph k) := ⟨Equiv.refl _,by intro a b;change (decode (repGraph k)).Adj a b ↔ _;rw [hG]⟩
  refine ⟨k,p.trans (rootPerm j).symm,f.trans E,?_⟩
  intro i
  rw [hR]
  change (Z i).image f={rootAt j (rootPerm j ((rootPerm j).symm (p i)))}
  rw [Equiv.apply_symm_apply]
  exact hf i

theorem native_reps_cover (X:NativeOrdered) : ∃ k:Fin 3,∃ p:P,NativeIso X (nativeRep k p) :=
  native_ordered_cover X.G X.Z (by simp) X.small X.valid X.minimal X.high

def OrderedNativeQuotient := Quotient nativeSetoid

def classMap (c:OrderedClass) : OrderedNativeQuotient :=
  Quotient.liftOn c.2 (fun p=>Quotient.mk nativeSetoid (nativeRep c.1 p))
    (by
      intro p r h
      apply Quotient.sound
      exact (native_rep_iso_iff c.1 c.1 p r).mpr
        (congrArg (fun x:Quotient (QuotientGroup.rightRel (RootGroup c.1))=>(⟨c.1,x⟩:OrderedClass)) (Quotient.sound h)))

theorem classMap_inj : Function.Injective classMap := by
  intro c d h
  obtain ⟨i,p,rfl⟩:=class_surjective c
  obtain ⟨j,r,rfl⟩:=class_surjective d
  change Quotient.mk nativeSetoid (nativeRep i p)=Quotient.mk nativeSetoid (nativeRep j r) at h
  exact (native_rep_iso_iff i j p r).mp (Quotient.exact h)

theorem classMap_surj : Function.Surjective classMap := by
  intro c
  obtain ⟨X,rfl⟩:=Quotient.exists_rep c
  obtain ⟨k,p,h⟩:=native_reps_cover X
  refine ⟨encodeClass k p,?_⟩
  exact (Quotient.sound h).symm

def orderedNativeEquiv : OrderedClass ≃ OrderedNativeQuotient :=
  Equiv.ofBijective classMap ⟨classMap_inj,classMap_surj⟩

/-- Exactly 39 isomorphism classes of the original minimum-order
counterexamples when the four deletion tests retain their indices.
A graph isomorphism must carry the i-th deletion set to the i-th
deletion set, not merely permute the four tests. -/
theorem exact_ordered_minimum_classes :
    Nat.card OrderedNativeQuotient=39 ∧ IsLeast {n:Nat|ElevenFinal.CounterexampleAt n} 13 := by
  exact ⟨(Nat.card_congr orderedNativeEquiv).symm.trans card_ordered_class,
    ElevenFinal.minimum_counterexample_order⟩

#print axioms nativeFromOrdered
#print axioms native_rep_iso_iff
#print axioms native_ordered_cover
#print axioms classMap_inj
#print axioms classMap_surj
#print axioms exact_ordered_minimum_classes
end
end LovaszMin.OrderedRoot
