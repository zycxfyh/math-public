/-
UNCOMPILED candidate: construct the native arm compression of a reduced
three-singleton-root graph, using previously proved finite matching and
native graph transport. The original basis → reduced hypotheses and
|D| ≤ 3 remain explicit obligations, not axioms.
-/
import LovaszBasisCompression

namespace LovaszMin.BasisCatalog

open Classical
noncomputable section

/-- Only proof inputs; no alternate graph, matching oracle or state
    machine. NoFreeK2 and IndependentU are the precise consequences of
    the reverse-operation basis arguments still to be proved in Lean. -/
structure ReducedInput {n : ℕ} (g : Graph n) (r : I→Fin n) where
  roots_inj : Function.Injective r
  minimal : Minimal g (marks r)
  selected : I→Fin n→Fin n
  valid : ∀ i, Matching g (some (r i)) (selected i)
  noFree : NoFreeK2 g r
  independent : IndependentU g r

abbrev RetainedVertex {n : ℕ} (g : Graph n) (r : I→Fin n) :=
  {v : Fin n // CoreRetained g r v}

def inducedCore {n : ℕ} (g : Graph n) (r : I→Fin n) :
    SimpleGraph (RetainedVertex g r) :=
  (decode g).induce {v | CoreRetained g r v}

variable {n : ℕ} {g : Graph n} {r : I→Fin n} (D : ReducedInput g r)
local notation "A" => leafIndices g r
local notation "C" => RetainedVertex g r
include D

def selectedPerfect : ∀ i, Perfect g (some (r i)) :=
  fun i => ⟨D.selected i,D.valid i⟩

/-- The previously defined bijection to actual unmarked degree-two
    vertices. It identifies each arm's unique middle. -/
noncomputable def middleEquiv :
    ArmIdx A ≃ {v : Fin n // U g r v} :=
  leafMiddleEquiv g r D.roots_inj D.minimal D.selected D.valid D.noFree D.independent

def middle (i : ArmIdx A) : Fin n := (middleEquiv D i).val

theorem middle_U (i : ArmIdx A) : U g r (middle D i) :=
  (middleEquiv D i).property

theorem middle_leaf (i : ArmIdx A) : Leaf g (r i.val) (middle D i) :=
  leafMiddleEquiv_leaf g r D.roots_inj D.minimal D.selected D.valid D.noFree D.independent i

theorem middle_injective : Function.Injective (middle D) := by
  intro i j h
  exact (middleEquiv D).injective (Subtype.ext h)

theorem middle_surjective_U {v : Fin n} (hv : U g r v) :
    ∃ i : ArmIdx A, middle D i=v := by
  obtain ⟨i,h⟩ := (middleEquiv D).surjective ⟨v,hv⟩
  exact ⟨i,congrArg Subtype.val h⟩

private theorem exists_attachment (i : ArmIdx A) :
    ∃ v, v≠middle D i ∧ Mid g (middle D i) (r i.val) v :=
  (leaf_yields_arm D.roots_inj D.minimal D.valid (middle_leaf D i)).2

def attachmentVal (i : ArmIdx A) : Fin n :=
  Classical.choose (exists_attachment D i)

theorem attachment_mid (i : ArmIdx A) :
    Mid g (middle D i) (r i.val) (attachmentVal D i) :=
  (Classical.choose_spec (exists_attachment D i)).2

def attachment (i : ArmIdx A) : C :=
  ⟨attachmentVal D i,
    arm_attachment_retained D.roots_inj (selectedPerfect D) D.independent
      (middle_leaf D i) (middle_U D i) (attachment_mid D i)⟩

theorem unarmed_root_retained {i : I} (hi : i∉A) :
    CoreRetained g r (r i) := by
  constructor
  · intro h
    exact h.1 i rfl
  · rintro ⟨j,hj,w,hw⟩
    have he := D.roots_inj hj
    subst j
    exact hi ((mem_leafIndices g r i).mpr ⟨w,hw⟩)

def coreRoot (i : I) : C :=
  if hi : i∈A then attachment D ⟨i,hi⟩
  else ⟨r i,unarmed_root_retained D hi⟩

@[simp] theorem coreRoot_armed (i : ArmIdx A) :
    coreRoot D i.val = attachment D i := by
  simp [coreRoot,i.property]

/-- The canonical reconstruction map to the original labels. -/
def restore : ExpandedV C A → Fin n
  | .inl v => v.val
  | .inr (i,false) => r i.val
  | .inr (i,true) => middle D i

theorem marked_leaf_not_core (i : ArmIdx A) :
    ¬ CoreRetained g r (r i.val) := by
  intro h
  exact h.2 ⟨i.val,rfl,middle D i,middle_leaf D i⟩

theorem restore_injective : Function.Injective (restore D) := by
  rintro (u|⟨i,b⟩) (v|⟨j,c⟩) h
  · exact congrArg Sum.inl (Subtype.ext h)
  · cases c
    · exfalso
      change u.val=r j.val at h
      exact marked_leaf_not_core D j (by rw [←h]; exact u.property)
    · exfalso
      change u.val=middle D j at h
      exact u.property.1 (by rw [h]; exact middle_U D j)
  · cases b
    · exfalso
      change r i.val=v.val at h
      exact marked_leaf_not_core D i (by rw [h]; exact v.property)
    · exfalso
      change middle D i=v.val at h
      exact v.property.1 (by rw [←h]; exact middle_U D i)
  · cases b <;> cases c
    · have hij : i=j := Subtype.ext (D.roots_inj h)
      subst j
      rfl
    · exact False.elim ((middle_U D j).1 i.val h.symm)
    · exact False.elim ((middle_U D i).1 j.val h)
    · have hij := middle_injective D h
      subst j
      rfl

theorem restore_surjective : Function.Surjective (restore D) := by
  intro v
  by_cases hu : U g r v
  · obtain ⟨i,hi⟩ := middle_surjective_U D hu
    exact ⟨.inr (i,true),hi⟩
  · by_cases hl : MarkedLeaf g r v
    · obtain ⟨i,hi,w,hw⟩ := hl
      let a : ArmIdx A := ⟨i,(mem_leafIndices g r i).mpr ⟨w,hw⟩⟩
      exact ⟨.inr (a,false),hi.symm⟩
    · exact ⟨.inl ⟨v,hu,hl⟩,rfl⟩

def restoreEquiv : ExpandedV C A ≃ Fin n :=
  Equiv.ofBijective (restore D) ⟨restore_injective D,restore_surjective D⟩

private theorem core_leaf_noadj (v : C) (i : ArmIdx A) :
    g.adj v.val (r i.val) ≠ true := by
  intro h
  have he := (middle_leaf D i v.val).mp (adj_symm h)
  exact v.property.1 (by rw [he]; exact middle_U D i)

private theorem core_middle_adj_iff (v : C) (i : ArmIdx A) :
    g.adj v.val (middle D i)=true ↔ v=coreRoot D i.val := by
  rw [coreRoot_armed D i]
  constructor
  · intro h
    rcases ((attachment_mid D i).2 v.val).mp (adj_symm h) with h' | h'
    · exact False.elim (v.property.2 ⟨i.val,h',middle D i,middle_leaf D i⟩)
    · exact Subtype.ext h'
  · intro h
    subst v
    exact adj_symm (((attachment_mid D i).2 (attachmentVal D i)).mpr (Or.inr rfl))

private theorem leaf_leaf_noadj (i j : ArmIdx A) :
    g.adj (r i.val) (r j.val) ≠ true := by
  intro h
  have he := (middle_leaf D i _).mp h
  exact (middle_U D i).1 j.val he.symm

private theorem leaf_mid_adj_iff (i j : ArmIdx A) :
    g.adj (r i.val) (middle D j)=true ↔ i=j := by
  constructor
  · intro h
    exact middle_injective D ((middle_leaf D i _).mp h).symm
  · rintro rfl
    exact (middle_leaf D i _).mpr rfl

private theorem mid_mid_noadj (i j : ArmIdx A) :
    g.adj (middle D i) (middle D j) ≠ true :=
  D.independent _ _ (middle_U D i) (middle_U D j)

/-- The matching-derived core, with exactly the identified arms grown
    back, is natively isomorphic to the original graph on Fin n.
    This is a source-level proof candidate, not checked yet. -/
def restoreIso : expand (inducedCore g r) A (coreRoot D) ≃g decode g where
  __ := restoreEquiv D
  map_rel_iff' := by
    rintro (u|⟨i,b⟩) (v|⟨j,c⟩)
    · rfl
    · cases c
      · change g.adj u.val (r j.val)=true ↔ false=true ∧ u=coreRoot D j.val
        simp [core_leaf_noadj D u j]
      · change g.adj u.val (middle D j)=true ↔ true=true ∧ u=coreRoot D j.val
        simp [core_middle_adj_iff D u j]
    · cases b
      · change g.adj (r i.val) v.val=true ↔ false=true ∧ v=coreRoot D i.val
        rw [g.symm]
        simp [core_leaf_noadj D v i]
      · change g.adj (middle D i) v.val=true ↔ true=true ∧ v=coreRoot D i.val
        rw [g.symm]
        simp [core_middle_adj_iff D v i]
    · cases b <;> cases c
      · change g.adj (r i.val) (r j.val)=true ↔ i=j ∧ false≠false
        simp [leaf_leaf_noadj D i j]
      · change g.adj (r i.val) (middle D j)=true ↔ i=j ∧ false≠true
        simp [leaf_mid_adj_iff D i j]
      · change g.adj (middle D i) (r j.val)=true ↔ i=j ∧ true≠false
        rw [g.symm]
        simp [leaf_mid_adj_iff D j i,eq_comm]
      · change g.adj (middle D i) (middle D j)=true ↔ i=j ∧ true≠true
        simp [mid_mid_noadj D i j]

theorem restoreIso_root (i : I) :
    restoreIso D (expandedRoot A (coreRoot D) i)=r i := by
  unfold expandedRoot
  split
  · rfl
  · change (coreRoot D i).val=r i
    simp [coreRoot, *]

/-- The actual rooted native compression certificate. It does not assume
    a finite catalog, and recovers every original edge and mark. -/
def compress : @ArmCompression (Fin n) C (decode g) r where
  H := inducedCore g r
  arms := A
  q := coreRoot D
  iso := restoreIso D
  root_eq := restoreIso_root D

#print axioms restore_injective
#print axioms restore_surjective
#print axioms restoreIso_root
#print axioms compress

/-
To assemble the theorem:
1. Transport the original NativePairing choices through restoreIso using
   its map_adj_iff and root_eq, restrict with restrict_arm_pairing.
   The resulting native core matches satisfy NativeAdmissible; minimality
   transports using native_expand_minimal_to_core and the native rooted
   graph isomorphism. Their selected edges are original core edges, hence
   retained_edges_single_color.
2. Transfer the finite core through the already-proved LovaszNative
   pairing_transport/minimal_transport to some Fin m; apply
   core_shape_under_six. Need formal Prop.2.5 bound |D|≤3, or original
   Lemma2.3 argument as noted in LovaszBasisCore, to obtain m≤6.
3. Construct the core equivalence (q injective/m=3; or m=1), then use
   expandIso and its root lemma to obtain the exact T(A) or Y(c) shape.
   A single core vertex can host at most one nonarmed original root.
4. Prove basis→NoFreeK2/IndependentU with the original inverse operations,
   and reverse each canonical shape to exact basis. These are actual
   remaining obligations; no complete classification claimed.
-/

end
end LovaszMin.BasisCatalog
