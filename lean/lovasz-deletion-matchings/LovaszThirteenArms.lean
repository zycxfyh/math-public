/- UNCOMPILED candidate. Genuine native matching equivalence for four
length-two marked leaf arms, edge-minimality transport and exact degree
count. The source imports existing native singleton pairing uniqueness;
no solver or new graph search. -/
import LovaszThirteenArmCore
import LovaszBipartiteBasisOps

namespace LovaszMin.ThirteenArms
open Classical ThirteenArmCore BipartiteBasis
noncomputable section

abbrev ArmV (C : Type*) := C ⊕ (Fin 4 × Bool)
def leaf {C : Type*} (i : Fin 4) : ArmV C := .inr (i,true)
def mid {C : Type*} (i : Fin 4) : ArmV C := .inr (i,false)

/-- An original 5-core with four explicitly attached length-two arms. -/
def armGraph {C : Type*} (K : SimpleGraph C) (attach : Fin 4 → C) : SimpleGraph (ArmV C) where
  Adj x y := match x,y with
    | .inl x,.inl y => K.Adj x y
    | .inl x,.inr (i,b) => b=false ∧ x=attach i
    | .inr (i,b),.inl x => b=false ∧ x=attach i
    | .inr (i,b),.inr (j,c) => i=j ∧ b≠c
  symm := by
    constructor
    rintro (x|⟨i,b⟩) (y|⟨j,c⟩) h
    · exact h.symm
    · exact h
    · exact h
    · exact ⟨h.1.symm,h.2.symm⟩
  loopless := by
    constructor
    rintro (x|⟨i,b⟩) h
    · exact K.loopless.irrefl x h
    · exact h.2 rfl

theorem arm_leaf_adj {C : Type*} (K : SimpleGraph C) (attach : Fin 4→C) (i : Fin 4) (x : ArmV C) :
    (armGraph K attach).Adj (leaf i) x ↔ x=mid i := by
  cases x with
  | inl x => simp [armGraph,leaf,mid]
  | inr x => obtain ⟨j,b⟩ := x; cases b <;> simp [armGraph,leaf,mid,eq_comm]

theorem arm_mid_adj {C : Type*} (K : SimpleGraph C) (attach : Fin 4→C) (i : Fin 4) (x : ArmV C) :
    (armGraph K attach).Adj (mid i) x ↔ x=leaf i ∨ x=Sum.inl (attach i) := by
  cases x with
  | inl x => simp [armGraph,leaf,mid]
  | inr x => obtain ⟨j,b⟩ := x; cases b <;> simp [armGraph,leaf,mid,eq_comm]

/-- Remove the forced arm pairs from any original deletion matching.
Deleting the i-th leaf forces the i-th midpoint to match its attachment,
while all other leaves match their own midpoints. -/
theorem arm_pairing_reverse {C : Type*} (K : SimpleGraph C) (attach : Fin 4→C) (i : Fin 4)
    {P : ArmV C→ArmV C→Prop} (hP : NativePairing (armGraph K attach) {leaf i} P) :
    NativePairing K {attach i} (fun x y=>P (.inl x) (.inl y)) := by
  have forced (j : Fin 4) (hj : j≠i) : P (leaf j) (mid j) := by
    obtain ⟨v,hv,_⟩ := hP.2.2 (leaf j) (by simp [leaf,hj])
    have he := (arm_leaf_adj K attach j v).mp (hP.2.1 _ _ hv).2.2
    rwa [he] at hv
  have exposed : P (mid i) (Sum.inl (attach i)) := by
    obtain ⟨v,hv,_⟩ := hP.2.2 (mid i) (by simp [leaf,mid])
    rcases (arm_mid_adj K attach i v).mp (hP.2.1 _ _ hv).2.2 with he|he
    · exact False.elim ((hP.2.1 _ _ hv).2.1 (by simp [he]))
    · rwa [he] at hv
  have noAtt (x : C) : ¬P (Sum.inl (attach i)) (Sum.inl x) := by
    intro he
    have hh := pairing_unique hP he (hP.1 _ _ exposed)
    simp [mid] at hh
  refine ⟨fun _ _ h=>hP.1 _ _ h,?_,?_⟩
  · intro x y he
    refine ⟨?_,?_,(hP.2.1 _ _ he).2.2⟩
    · intro hx
      have hx' : x=attach i := by simpa using hx
      subst x
      exact noAtt y he
    · intro hy
      have hy' : y=attach i := by simpa using hy
      subst y
      exact noAtt x (hP.1 _ _ he)
  · intro x hx
    obtain ⟨v,hv,hu⟩ := hP.2.2 (.inl x) (by simp [leaf])
    cases v with
    | inl y=>exact ⟨y,hv,fun z hz=>Sum.inl.inj (hu _ hz)⟩
    | inr v=>
      obtain ⟨j,b⟩ := v
      have hadj := (hP.2.1 _ _ hv).2.2
      change b=false ∧ x=attach j at hadj
      obtain ⟨rfl,hxa⟩ := hadj
      by_cases hj:j=i
      · subst j
        exact False.elim (hx (by simp [hxa]))
      · have he := pairing_unique hP (hP.1 _ _ hv) (hP.1 _ _ (forced j hj))
        simp [leaf] at he

theorem arm_perfect_reverse {C : Type*} (K : SimpleGraph C) (attach : Fin 4→C) (i : Fin 4) :
    NativePerfect (armGraph K attach) {leaf i} → NativePerfect K {attach i} := by
  rintro ⟨P,hP⟩
  exact ⟨_,arm_pairing_reverse K attach i hP⟩

/-- Conversely, any retained core matching extends by precisely these
four forced arm edges. Core attachments need not initially be distinct. -/
theorem arm_perfect_forward {C : Type*} (K : SimpleGraph C) (attach : Fin 4→C) (i : Fin 4) :
    NativePerfect K {attach i} → NativePerfect (armGraph K attach) {leaf i} := by
  rintro ⟨P,hP⟩
  let Q : ArmV C→ArmV C→Prop := fun x y=>match x,y with
    | .inl x,.inl y => P x y
    | .inl x,.inr (j,b) => j=i ∧ b=false ∧ x=attach i
    | .inr (j,b),.inl x => j=i ∧ b=false ∧ x=attach i
    | .inr (j,b),.inr (k,d) => j=k ∧ j≠i ∧ b≠d
  refine ⟨Q,?_,?_,?_⟩
  · rintro (x|⟨j,b⟩) (y|⟨k,d⟩) h
    · exact hP.1 _ _ h
    · exact h
    · exact h
    · exact ⟨h.1.symm,h.1 ▸ h.2.1,h.2.2.symm⟩
  · rintro (x|⟨j,b⟩) (y|⟨k,d⟩) h
    · exact ⟨by simp [leaf],by simp [leaf],(hP.2.1 _ _ h).2.2⟩
    · obtain ⟨rfl,rfl,rfl⟩ := h
      exact ⟨by simp [leaf],by simp [leaf],rfl,rfl⟩
    · obtain ⟨rfl,rfl,rfl⟩ := h
      exact ⟨by simp [leaf],by simp [leaf],rfl,rfl⟩
    · obtain ⟨rfl,hn,hd⟩ := h
      exact ⟨by simp [leaf,hn],by simp [leaf,hn],rfl,hd⟩
  · rintro (x|⟨j,b⟩) hx
    · by_cases he:x=attach i
      · subst x
        refine ⟨mid i,⟨rfl,rfl,rfl⟩,?_⟩
        rintro (y|⟨j,b⟩) hy
        · exact False.elim ((hP.2.1 _ _ hy).1 (by simp))
        · obtain ⟨rfl,rfl,_⟩ := hy
          rfl
      · obtain ⟨y,hy,hu⟩ := hP.2.2 x (by simpa using he)
        refine ⟨.inl y,hy,?_⟩
        rintro (z|⟨j,b⟩) hz
        · exact congrArg Sum.inl (hu _ hz)
        · exact False.elim (he hz.2.2)
    · by_cases hj:j=i
      · subst j
        cases b
        · refine ⟨.inl (attach i),⟨rfl,rfl,rfl⟩,?_⟩
          rintro (x|⟨k,d⟩) h
          · exact congrArg Sum.inl h.2.2
          · exact False.elim (h.2.1 rfl)
        · exact False.elim (hx (by simp [leaf]))
      · refine ⟨.inr (j,!b),⟨rfl,hj,by cases b <;> decide⟩,?_⟩
        rintro (x|⟨k,d⟩) h
        · exact False.elim (hj h.1)
        · obtain ⟨rfl,_,hd⟩ := h
          cases b <;> cases d <;> simp_all

theorem arm_perfect_iff {C : Type*} (K : SimpleGraph C) (attach : Fin 4→C) (i : Fin 4) :
    NativePerfect (armGraph K attach) {leaf i} ↔ NativePerfect K {attach i} :=
  ⟨arm_perfect_reverse K attach i,arm_perfect_forward K attach i⟩

theorem arm_remove_core {C : Type*} (K : SimpleGraph C) (attach : Fin 4→C) (a b : C) :
    nativeRemove (armGraph K attach) (.inl a) (.inl b) = armGraph (nativeRemove K a b) attach := by
  ext x y
  cases x <;> cases y <;> simp [armGraph,nativeRemove]

theorem core_admissible_minimal {C : Type*} (K : SimpleGraph C) (attach : Fin 4→C)
    (ha : ∀ i,NativePerfect (armGraph K attach) {leaf i})
    (hm : ∀ a b,(armGraph K attach).Adj a b→∃ i,
      ¬NativePerfect (nativeRemove (armGraph K attach) a b) {leaf i}) :
    (∀ i,NativePerfect K {attach i}) ∧
    (∀ a b,K.Adj a b→∃ i,¬NativePerfect (nativeRemove K a b) {attach i}) := by
  refine ⟨fun i=>(arm_perfect_iff K attach i).mp (ha i),?_⟩
  intro a b he
  obtain ⟨i,hi⟩ := hm (.inl a) (.inl b) he
  rw [arm_remove_core] at hi
  exact ⟨i,fun hp=>hi ((arm_perfect_iff _ _ i).mpr hp)⟩

/-- Exact degree projection: all arm nodes have degree 1 or 2, and
the old core degree changes by exactly attachment multiplicity. -/
theorem leaf_degree {C : Type*} [Fintype C] (K : SimpleGraph C) (attach : Fin 4→C) (i : Fin 4) :
    nativeDegree (armGraph K attach) (leaf i)=1 := by
  have he : Finset.univ.filter ((armGraph K attach).Adj (leaf i))={mid i} := by
    ext x
    simp [arm_leaf_adj]
  unfold nativeDegree
  rw [he]
  simp

theorem mid_degree {C : Type*} [Fintype C] (K : SimpleGraph C) (attach : Fin 4→C) (i : Fin 4) :
    nativeDegree (armGraph K attach) (mid i)=2 := by
  have he : Finset.univ.filter ((armGraph K attach).Adj (mid i))={leaf i,Sum.inl (attach i)} := by
    ext x
    simp [arm_mid_adj]
  unfold nativeDegree
  rw [he]
  simp [leaf]

theorem old_degree {C : Type*} [Fintype C] (K : SimpleGraph C) (attach : Fin 4→C) (v : C) :
    nativeDegree (armGraph K attach) (.inl v)=nativeDegree K v+attachmentCount attach v := by
  let F := Finset.univ.filter (K.Adj v)
  let H := Finset.univ.filter (fun i=>attach i=v)
  have he : Finset.univ.filter ((armGraph K attach).Adj (.inl v))=
      F.image Sum.inl ∪ H.image mid := by
    ext x
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_union,Finset.mem_image]
    cases x with
    | inl x => simp [armGraph,F,H,mid]
    | inr x =>
      obtain ⟨i,b⟩ := x
      cases b <;> simp [armGraph,F,H,mid,eq_comm]
  have hd : Disjoint (F.image Sum.inl) (H.image mid) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hy
    simp [mid] at hi
  have hinj : Function.Injective (@mid C) := by
    intro a b h
    exact congrArg Prod.fst (Sum.inr.inj h)
  unfold nativeDegree attachmentCount
  rw [he,Finset.card_union_of_disjoint hd,Finset.card_image_of_injective _ Sum.inl_injective,
    Finset.card_image_of_injective _ hinj]

/-- If all five old vertices are high in the expanded graph, the
genuine original minimal matching condition forces the bow-tie
structure. This is the normalized-arm version; separate orientation
from arbitrary original named vertices is a remaining bridge. -/
theorem normalized_bowtie {C : Type*} [Fintype C] (K : SimpleGraph C) (attach : Fin 4→C)
    (hn : Fintype.card C=5)
    (ha : ∀ i,NativePerfect (armGraph K attach) {leaf i})
    (hm : ∀ a b,(armGraph K attach).Adj a b→∃ i,
      ¬NativePerfect (nativeRemove (armGraph K attach) a b) {leaf i})
    (hhi : ∀ v,3≤nativeDegree (armGraph K attach) (.inl v)) :
    ∃ h : C, ∃ m : Fin 4→Fin 4,
      Function.Injective attach ∧ (∀ i,attach i≠h) ∧ (∀ v,K.Adj h v ↔ v≠h) ∧
      Function.Involutive m ∧ (∀ i,m i≠i) ∧
      ∀ i j,K.Adj (attach i) (attach j) ↔ j=m i := by
  obtain ⟨ha',hm'⟩ := core_admissible_minimal K attach ha hm
  apply five_core_bowtie K attach hn ha' hm'
  intro v
  have h := hhi v
  rw [old_degree,nativeDegree_eq_mathlib] at h
  exact h

end
end LovaszMin.ThirteenArms