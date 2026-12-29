import LovaszOrderedRootGroups
namespace LovaszMin.OrderedRoot
open Classical ExactFiveGrowth FourSmallGeneral FourGenericContractionGeometry
  ThirteenDistinctCandidate
noncomputable section

theorem concrete_standard (j:Fin 3) :
    ∃ k:Fin 3,∃ t:Fin 4≃Fin 4,Nonempty (Realization (graphAt j) (rootAt j∘t) (standard k)) :=
  sharp13_canonical_realization (graphAt j) (rootAt j) (admissible j) (minimal j) (high_count_true j)

def index (j:Fin 3) : Fin 3 := Classical.choose (concrete_standard j)
def rootPerm (j:Fin 3) : P := Classical.choose (Classical.choose_spec (concrete_standard j))
def real (j:Fin 3) : Realization (graphAt j) (rootAt j∘rootPerm j) (standard (index j)) :=
  Classical.choice (Classical.choose_spec (Classical.choose_spec (concrete_standard j)))

theorem index_inj : Function.Injective index := by
  intro i j h
  by_contra hn
  have R:Realization (graphAt i) (rootAt i∘rootPerm i) (standard (index j)) := by
    rw [←h];exact real i
  exact pairwise_noniso i j hn ⟨realizationIso R (real j)⟩

def concreteIndex : Fin 3 ≃ Fin 3 :=
  (Equiv.ofBijective index ⟨index_inj,Finite.surjective_of_injective index_inj⟩).symm

def repGraph (k:Fin 3) : Graph 13 := graphAt (concreteIndex k)
def repRoot (k:Fin 3) : Fin 4→Fin 13 := rootAt (concreteIndex k)∘rootPerm (concreteIndex k)

def repRealization (k:Fin 3) : Realization (repGraph k) (repRoot k) (standard k) := by
  have h:index (concreteIndex k)=k := (Equiv.ofBijective index ⟨index_inj,Finite.surjective_of_injective index_inj⟩).apply_symm_apply k
  have R := real (concreteIndex k)
  rw [h] at R
  exact R

theorem reps_pairwise (i j:Fin 3) (h:i≠j) : ¬Nonempty (decode (repGraph i) ≃g decode (repGraph j)) :=
  pairwise_noniso _ _ (fun e=>h (concreteIndex.injective e))

theorem reps_root_inj (k:Fin 3) : Function.Injective (repRoot k) :=
  realized_root_inj (repRealization k)

def OrderedWitness (g:Graph 13) (q:Fin 4→Fin 13) : Prop :=
  AdmissibleT g (marksQ q) ∧ MinimalT g (marksQ q) ∧ ¬ Bipartite g ∧ (High g).card=5

def OrderedIso {n N:Nat} (g:Graph n) (q:Fin 4→Fin n) (h:Graph N) (r:Fin 4→Fin N) : Prop :=
  ∃ e:decode g ≃g decode h,∀ i,e (q i)=r i

theorem ordered_reps_witness (k:Fin 3) (p:P) : OrderedWitness (repGraph k) (repRoot k∘p) := by
  let j:=concreteIndex k
  let t:=rootPerm j
  have ha : AdmissibleT (repGraph k) (marksQ (repRoot k∘p)) := fun i => admissible j (t (p i))
  have hm : MinimalT (repGraph k) (marksQ (repRoot k∘p)) := by
    intro a b he
    obtain ⟨i,hi⟩:=minimal j a b he
    refine ⟨p.symm (t.symm i),?_⟩
    change ¬Perfect (removeEdge (graphAt j) a b) (some (rootAt j (t (p (p.symm (t.symm i))))))
    simpa [marksAt] using hi
  exact ⟨ha,hm,nonbip j,high_count_true j⟩

theorem ordered_reps_cover (g:Graph 13) (q:Fin 4→Fin 13)
    (hg:OrderedWitness g q) :
    ∃ (k:Fin 3) (p:P),OrderedIso g q (repGraph k) (repRoot k∘p) := by
  obtain ⟨k,t,⟨R⟩⟩:=sharp13_canonical_realization g q hg.1 hg.2.1 hg.2.2.2
  refine ⟨k,t.symm,realizationIso R (repRealization k),?_⟩
  intro i
  simpa using realization_iso_roots R (repRealization k) (t.symm i)

theorem same_type_iff_coset (k:Fin 3) (p r:P) :
    OrderedIso (repGraph k) (repRoot k∘p) (repGraph k) (repRoot k∘r) ↔
      QuotientGroup.rightRel (RootGroup k) p r := by
  rw [QuotientGroup.rightRel_apply,root_mem,←standard_root_action (repRealization k)]
  constructor
  · rintro ⟨e,he⟩
    refine ⟨e,?_⟩
    intro i
    have H:=he (p.symm i)
    change e (repRoot k (p (p.symm i)))=repRoot k (r (p.symm i)) at H
    rw [p.apply_symm_apply] at H
    exact H
  · rintro ⟨e,he⟩
    refine ⟨e,?_⟩
    intro i
    have H:=he (p i)
    change e (repRoot k (p i))=repRoot k (r (p.symm (p i))) at H
    rw [p.symm_apply_apply] at H
    exact H

def OrderedClass := Σ k:Fin 3, Quotient (QuotientGroup.rightRel (RootGroup k))

def encodeClass (k:Fin 3) (p:P) : OrderedClass :=
  ⟨k,Quotient.mk _ p⟩

theorem represented_iso_iff (i j:Fin 3) (p r:P) :
    OrderedIso (repGraph i) (repRoot i∘p) (repGraph j) (repRoot j∘r) ↔
      encodeClass i p=encodeClass j r := by
  constructor
  · rintro ⟨e,he⟩
    have hij:i=j := by by_contra h;exact reps_pairwise i j h ⟨e⟩
    subst j
    have h := Quotient.sound ((same_type_iff_coset i p r).mp ⟨e,he⟩)
    exact congrArg (fun x:Quotient (QuotientGroup.rightRel (RootGroup i))=>(⟨i,x⟩:OrderedClass)) h
  · intro h
    have hij:i=j:=congrArg Sigma.fst h
    subst j
    have he : (Quotient.mk (QuotientGroup.rightRel (RootGroup i)) p) = Quotient.mk _ r := by
      exact eq_of_heq (Sigma.mk.inj_iff.mp h).2
    exact (same_type_iff_coset i p r).mpr (Quotient.exact he)

theorem class_surjective : ∀ c:OrderedClass,∃ (k:Fin 3) (p:P),encodeClass k p=c := by
  rintro ⟨k,c⟩
  obtain ⟨p,rfl⟩:=Quotient.exists_rep c
  exact ⟨k,p,rfl⟩

theorem card_ordered_class : Nat.card OrderedClass=39 := by
  have h (k:Fin 3) : Nat.card (Quotient (QuotientGroup.rightRel (RootGroup k))) = Nat.card (P ⧸ RootGroup k) :=
    Nat.card_congr (QuotientGroup.quotientRightRelEquivQuotientLeftRel (RootGroup k))
  haveI (k:Fin 3) : Finite (Quotient (QuotientGroup.rightRel (RootGroup k))) := Quotient.finite _
  unfold OrderedClass
  rw [Nat.card_sigma]
  rw [Fin.sum_univ_three]
  rw [h,h,h,quotient_group_counts.1,quotient_group_counts.2.1,quotient_group_counts.2.2]

#print axioms ordered_reps_witness
#print axioms ordered_reps_cover
#print axioms same_type_iff_coset
#print axioms represented_iso_iff
#print axioms card_ordered_class
end
end LovaszMin.OrderedRoot
