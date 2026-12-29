import LovaszThirteenArmRealize

namespace LovaszMin.ThirteenArmAudit
open Classical BipartiteBasis ThirteenArms ThirteenArmNormalize ThirteenArmSignatures ThirteenArmRealize
noncomputable section

def relabel (m n : ThirteenArmSignatures.Pairing) (p : Fin 4 ≃ Fin 4)
    (h : ∀ i,p (m.val i)=n.val (p i)) : canonical m ≃g canonical n where
  toEquiv := Equiv.sumCongr (Equiv.optionCongr p) (Equiv.prodCongr p (Equiv.refl Bool))
  map_rel_iff' := by
    rintro (x|⟨i,b⟩) (y|⟨j,c⟩)
    · cases x with
      | none => cases y <;> rfl
      | some i =>
        cases y with
        | none => rfl
        | some j =>
          change p j=n.val (p i) ↔ j=m.val i
          rw [←h,p.injective.eq_iff]
    · cases x with
      | none => simp [canonical,armGraph]
      | some k =>
        change (c=false ∧ some (p k)=some (p j)) ↔ (c=false ∧ some k=some j)
        simp [p.injective.eq_iff]
    · cases y with
      | none => simp [canonical,armGraph]
      | some k =>
        change (b=false ∧ some (p k)=some (p i)) ↔ (b=false ∧ some k=some i)
        simp [p.injective.eq_iff]
    · change (p i=p j ∧ b≠c) ↔ (i=j ∧ b≠c)
      rw [p.injective.eq_iff]

theorem one_unlabelled_class (m : ThirteenArmSignatures.Pairing) :
    ∃ e : canonical pairingA ≃g canonical m, ∃ p : Fin 4 ≃ Fin 4,
      ∀ i,e (leaf i)=leaf (p i) := by
  rcases pairing_three m.val m.property.1 m.property.2 with ha|hb|hc
  · have hm : m=pairingA := Subtype.ext ha
    subst m
    exact ⟨relabel pairingA pairingA (Equiv.refl _) (fun _=>rfl),Equiv.refl _,fun _=>rfl⟩
  · have hm : m=pairingB := Subtype.ext hb
    subst m
    let p := Equiv.swap (1 : Fin 4) 2
    have hp : ∀ i,p (pairingA.val i)=pairingB.val (p i) := by
      intro i
      fin_cases i <;> decide
    exact ⟨relabel pairingA pairingB p hp,p,fun _=>rfl⟩
  · have hm : m=pairingC := Subtype.ext hc
    subst m
    let p := Equiv.swap (1 : Fin 4) 3
    have hp : ∀ i,p (pairingA.val i)=pairingC.val (p i) := by
      intro i
      fin_cases i <;> decide
    exact ⟨relabel pairingA pairingC p hp,p,fun _=>rfl⟩

/-- Original Mathlib matching formulation and the exact fixed-root
signature classification on the stated leaf-arm subclass. -/
theorem original_four_arm_classification {V : Type*} [Fintype V] (G : SimpleGraph V)
    (root mate : Fin 4→V) (hn : Fintype.card V=13) (hi : Function.Injective root)
    (hl : ∀ i,Leaf G (root i) (mate i)) (hm : ∀ i,nativeDegree G (mate i)=2)
    (ha : ∀ i,∃ M : G.Subgraph, M.verts=(↑({root i} : Finset V) : Set V)ᶜ ∧ M.IsMatching)
    (hmin : ∀ a b,G.Adj a b→∃ i,¬∃ M : (nativeRemove G a b).Subgraph,
        M.verts=(↑({root i} : Finset V) : Set V)ᶜ ∧ M.IsMatching)
    (hh : 4 < (Finset.univ.filter fun v=>3≤nativeDegree G v).card) :
    ∃! m : ThirteenArmSignatures.Pairing, ∃ e : canonical m ≃g G,∀ i,e (leaf i)=root i := by
  apply original_has_unique_signature G root mate hn hi hl hm
  · intro i
    exact (nativePerfect_iff_subgraphMatching _ _).mpr (ha i)
  · intro a b hab
    obtain ⟨i,h⟩ := hmin a b hab
    exact ⟨i,fun hp=>h ((nativePerfect_iff_subgraphMatching _ _).mp hp)⟩
  · exact hh

example : ¬ ∃ e : canonical pairingA ≃g canonical pairingB, ∀ i,e (leaf i)=leaf i := by
  rintro ⟨e,he⟩
  have h := canonical_signature_unique _ _ e he
  have h0 := congrArg (fun p : ThirteenArmSignatures.Pairing => p.val 0) h
  change (1 : Fin 4) = 2 at h0
  contradiction

example : ¬ ∃ e : canonical pairingA ≃g canonical pairingC, ∀ i,e (leaf i)=leaf i := by
  rintro ⟨e,he⟩
  have h := canonical_signature_unique _ _ e he
  have h0 := congrArg (fun p : ThirteenArmSignatures.Pairing => p.val 0) h
  change (1 : Fin 4) = 3 at h0
  contradiction

example : ¬ ∃ e : canonical pairingB ≃g canonical pairingC, ∀ i,e (leaf i)=leaf i := by
  rintro ⟨e,he⟩
  have h := canonical_signature_unique _ _ e he
  have h0 := congrArg (fun p : ThirteenArmSignatures.Pairing => p.val 0) h
  change (2 : Fin 4) = 3 at h0
  contradiction

example : ¬NativeBipartite (canonical pairingA) := canonical_nonbipartite _
example : ¬NativeBipartite (canonical pairingB) := canonical_nonbipartite _
example : ¬NativeBipartite (canonical pairingC) := canonical_nonbipartite _
example : Fintype.card ThirteenArmSignatures.Pairing=3 := pairing_count
#print axioms ThirteenArmCore.five_core_bowtie
#print axioms arm_pairing_reverse
#print axioms arm_perfect_iff
#print axioms core_admissible_minimal
#print axioms arms_disjoint
#print axioms armIso
#print axioms core_all_high
#print axioms original_arm_bowtie
#print axioms pairing_count
#print axioms canonical_signature_unique
#print axioms original_has_unique_signature
#print axioms canonical_minimal
#print axioms canonical_nonbipartite
#print axioms canonical_high_exact
#print axioms every_signature_realized
#print axioms relabel
#print axioms one_unlabelled_class
#print axioms original_four_arm_classification
end
end LovaszMin.ThirteenArmAudit
