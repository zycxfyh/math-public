import Q810CounterexampleCoreCoefficients
import Q810CounterexampleAverage
import Q810CounterexampleAttachmentRestriction

namespace Q810.Counterexample
open SimpleGraph Finset
open scoped BigOperators

noncomputable def rootEmbedding {n : ℕ} (Y : CoverData n) : Fin 4 ↪ Label n :=
  ⟨rootLabel Y,rootLabel_inj Y⟩

noncomputable def rootPresent {n : ℕ} (Y : CoverData n) (T : Finset (Fin 4)) : Finset (Label n) :=
  T.map (rootEmbedding Y)

theorem core_eq_map {n : ℕ} (Y : CoverData n) :
    core Y = rootPresent Y Finset.univ := by
  ext x
  rw [mem_core_iff]
  simp only [rootPresent,Finset.mem_map,Finset.mem_univ,true_and]
  exact ⟨fun ⟨i,h⟩=>⟨i,h.symm⟩,fun ⟨i,h⟩=>⟨i,h.symm⟩⟩

theorem core_card_four {n : ℕ} (Y : CoverData n) : (core Y).card=4 := by
  simp [core_eq_map Y,rootPresent]

@[simp] theorem root_mem_present {n : ℕ} (Y : CoverData n) (T : Finset (Fin 4)) (i : Fin 4) :
    rootLabel Y i ∈ rootPresent Y T ↔ i∈T := by
  simp [rootPresent,rootEmbedding,Finset.mem_map,(rootLabel_inj Y).eq_iff]

theorem rootPresent_subset {n : ℕ} (Y : CoverData n) (T : Finset (Fin 4)) :
    rootPresent Y T ⊆ core Y := by
  rw [core_eq_map]
  exact Finset.map_subset_map.mpr (Finset.subset_univ _)

theorem coreKeep_eq_iff {n : ℕ} (Y : CoverData n) (S : Finset (Label n)) (T : Finset (Fin 4)) :
    coreKeep Y S=T ↔ rootPresent Y T⊆S ∧ Disjoint S (core Y \ rootPresent Y T) := by
  classical
  constructor
  · intro he
    constructor
    · intro x hx
      obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hx
      apply (mem_coreKeep Y S i).mp
      rwa [he]
    · rw [Finset.disjoint_left]
      intro x hx hnot
      obtain ⟨hc,hp⟩:=Finset.mem_sdiff.mp hnot
      obtain ⟨i,rfl⟩:=(mem_core_iff Y x).mp hc
      apply hp
      apply (root_mem_present Y T i).mpr
      rw [←he]
      exact (mem_coreKeep Y S i).mpr hx
  · rintro ⟨hp,ha⟩
    ext i
    rw [mem_coreKeep,←root_mem_present Y T i]
    constructor
    · intro hi
      by_contra hn
      exact (Finset.disjoint_left.mp ha) hi (Finset.mem_sdiff.mpr
        ⟨(mem_core_iff Y _).mpr ⟨i,rfl⟩,hn⟩)
    · exact fun h=>hp h

noncomputable def leftEmb (n : ℕ) : Fin n ↪ Label n := ⟨leftLabel,leftLabel_inj n⟩
noncomputable def rightEmb (n : ℕ) : Fin n ↪ Label n := ⟨rightLabel,rightLabel_inj n⟩

noncomputable def privateBlock {n : ℕ} (Y : CoverData n) (i : Fin 4) : Finset (Label n) :=
  if i=0 then (Finset.univ \ {Y.root}).map (leftEmb n)
  else if i=3 then (Finset.univ \ {Y.root}).map (rightEmb n)
  else ∅

noncomputable def preKeep {A B : Type*} [Fintype A] (f : A → B) (S : Finset B) : Finset A := by
  classical
  exact Finset.univ.filter (fun x=>f x∈S)

@[simp] theorem mem_preKeep {A B : Type*} [Fintype A] (f : A → B) (S : Finset B) (x : A) :
    x∈preKeep f S ↔ f x∈S := by
  classical
  simp [preKeep]

noncomputable def portEval {n : ℕ} (Y : CoverData n) (i : Fin 4)
    (R : Finset (Label n)) : ℚ :=
  if i=0 then compSize Y.G ({Y.root} ∪ preKeep leftLabel R) Y.root
  else if i=3 then compSize Y.G ({Y.root} ∪ preKeep rightLabel R) Y.root
  else 1

theorem privateBlock_block {n : ℕ} (Y : CoverData n) {i : Fin 4} {x : Label n}
    (h : x∈privateBlock Y i) : blockOf x=i := by
  classical
  fin_cases i <;> simp [privateBlock] at h
  · obtain ⟨a,ha,rfl⟩:=h
    simp [leftEmb]
  · obtain ⟨a,ha,rfl⟩:=h
    simp [rightEmb]

theorem privateBlock_disjoint {n : ℕ} (Y : CoverData n) {i j : Fin 4} (hne : i≠j) :
    Disjoint (privateBlock Y i) (privateBlock Y j) := by
  classical
  rw [Finset.disjoint_left]
  intro x hx hy
  exact hne ((privateBlock_block Y hx).symm.trans (privateBlock_block Y hy))

theorem privateBlock_not_core {n : ℕ} (Y : CoverData n) {i : Fin 4} {x : Label n}
    (h : x∈privateBlock Y i) : x∉core Y := by
  classical
  intro hc
  obtain ⟨j,hj⟩:=(mem_core_iff Y x).mp hc
  have hj' := congrArg (@blockOf n) hj
  rw [block_root,privateBlock_block Y h] at hj'
  subst j
  fin_cases i <;> simp [privateBlock] at h
  · obtain ⟨a,ha,he⟩:=h
    have hne : a≠Y.root := ha
    apply hne
    apply leftLabel_inj n
    exact he.trans (by simpa [leftEmb,rootLabel] using hj)
  · obtain ⟨a,ha,he⟩:=h
    have hne : a≠Y.root := ha
    apply hne
    apply rightLabel_inj n
    exact he.trans (by simpa [rightEmb,rootLabel] using hj)

theorem avg_map_preKeep {A B : Type*} [Fintype A] [DecidableEq A] [DecidableEq B]
    (f : A ↪ B) (U : Finset A) (g : Finset A → ℚ) :
    avg (U.map f) (fun S=>g (preKeep f S)) = avg U g := by
  classical
  have hmap (S : Finset A) : preKeep f (S.map f)=S := by
    ext x
    simp [Finset.mem_map,f.injective.eq_iff]
  unfold avg
  rw [Finset.card_map]
  congr 1
  refine Finset.sum_bij' (fun S _=>preKeep f S) (fun T _=>T.map f) ?_ ?_ ?_ ?_ ?_
  · intro S hS
    apply Finset.mem_powerset.mpr
    intro x hx
    obtain ⟨y,hy,he⟩:=Finset.mem_map.mp
      ((Finset.mem_powerset.mp hS) ((mem_preKeep f S x).mp hx))
    exact f.injective he ▸ hy
  · intro T hT
    exact Finset.mem_powerset.mpr (Finset.map_subset_map.mpr (Finset.mem_powerset.mp hT))
  · intro S hS
    ext z
    constructor
    · intro hz
      obtain ⟨x,hx,rfl⟩:=Finset.mem_map.mp hz
      exact (mem_preKeep f S x).mp hx
    · intro hz
      obtain ⟨x,hx,rfl⟩:=Finset.mem_map.mp ((Finset.mem_powerset.mp hS) hz)
      exact Finset.mem_map.mpr ⟨x,(mem_preKeep f S x).mpr hz,rfl⟩
  · intro T hT
    exact hmap T
  · intro S hS
    rfl

theorem avg_portEval {n : ℕ} (Y : CoverData n) (i : Fin 4) :
    avg (privateBlock Y i) (portEval Y i) = coreWeight (rootMean Y) i := by
  classical
  fin_cases i
  · simp only [privateBlock,portEval,coreWeight,show (0:Fin 4)=0 from rfl,true_or,if_pos]
    unfold rootMean condAvg
    simp only [Finset.union_empty]
    exact avg_map_preKeep (leftEmb n) (Finset.univ \ {Y.root})
      (fun T=>(compSize Y.G ({Y.root} ∪ T) Y.root : ℚ))
  · norm_num [privateBlock,portEval,coreWeight]
    exact avg_one _
  · norm_num [privateBlock,portEval,coreWeight]
    exact avg_one _
  · simp only [privateBlock,portEval,coreWeight,show (3:Fin 4)≠0 by decide,
      show (3:Fin 4)=3 from rfl,false_or,if_pos,if_neg]
    unfold rootMean condAvg
    simp only [Finset.union_empty]
    exact avg_map_preKeep (rightEmb n) (Finset.univ \ {Y.root})
      (fun T=>(compSize Y.G ({Y.root} ∪ T) Y.root : ℚ))

theorem portSet_card_left {n : ℕ} (Y : CoverData n) (S : Finset (Label n)) :
    (portSet Y S 0).card = compSize Y.G (leftRetained S) Y.root := by
  classical
  let T := (leftRetained S).filter (fun a=>sameComp Y.G (leftRetained S) Y.root a)
  have hconn (a : Fin n) :
      leftLabel a ∈ portSet Y S 0 ↔ a∈T := by
    rw [mem_portSet]
    have he := lifted_same_block Y pathCoreG S
      (x:=leftLabel a) (y:=leftLabel Y.root) (by simp)
    rw [←graphG_lifted] at he
    change sameComp (attachments Y) S (leftLabel a) (leftLabel Y.root) ↔ a∈T
    rw [←he,sameComp_left_iff]
    constructor
    · intro h
      exact Finset.mem_filter.mpr ⟨h.1,attachRel_symm h⟩
    · intro h
      exact attachRel_symm (Finset.mem_filter.mp h).2
  have he : T.map (leftEmb n)=portSet Y S 0 := by
    ext x
    constructor
    · intro hx
      obtain ⟨a,ha,rfl⟩:=Finset.mem_map.mp hx
      exact (hconn a).mpr ha
    · intro hx
      obtain ⟨a,rfl⟩:=(blockOf_left_iff x).mp (portSet_block Y S hx)
      exact Finset.mem_map.mpr ⟨a,(hconn a).mp hx,rfl⟩
  change _ = T.card
  rw [←he,Finset.card_map]

theorem portSet_card_right {n : ℕ} (Y : CoverData n) (S : Finset (Label n)) :
    (portSet Y S 3).card = compSize Y.G (rightRetained S) Y.root := by
  classical
  let T := (rightRetained S).filter (fun a=>sameComp Y.G (rightRetained S) Y.root a)
  have hconn (a : Fin n) :
      rightLabel a ∈ portSet Y S 3 ↔ a∈T := by
    rw [mem_portSet]
    have he := lifted_same_block Y pathCoreG S
      (x:=rightLabel a) (y:=rightLabel Y.root) (by simp)
    rw [←graphG_lifted] at he
    norm_num [rootLabel]
    rw [←he,sameComp_right_iff]
    constructor
    · intro h
      exact Finset.mem_filter.mpr ⟨h.1,attachRel_symm h⟩
    · intro h
      exact attachRel_symm (Finset.mem_filter.mp h).2
  have he : T.map (rightEmb n)=portSet Y S 3 := by
    ext x
    constructor
    · intro hx
      obtain ⟨a,ha,rfl⟩:=Finset.mem_map.mp hx
      exact (hconn a).mpr ha
    · intro hx
      obtain ⟨a,rfl⟩:=(blockOf_right_iff x).mp (portSet_block Y S hx)
      exact Finset.mem_map.mpr ⟨a,(hconn a).mp hx,rfl⟩
  change _ = T.card
  rw [←he,Finset.card_map]

theorem midB_only_block {n : ℕ} {x : Label n} (h : blockOf x=1) : x=midB n := by
  cases he:(labelEquiv n).symm x with
  | inl a => cases a <;> simp [blockOf,he] at h
  | inr j =>
    have hj:j=0∨j=1:=by omega
    rcases hj with rfl|rfl
    · exact (labelEquiv n).symm.injective (by simp [he,midB])
    · simp [blockOf,he] at h

theorem midC_only_block {n : ℕ} {x : Label n} (h : blockOf x=2) : x=midC n := by
  cases he:(labelEquiv n).symm x with
  | inl a => cases a <;> simp [blockOf,he] at h
  | inr j =>
    have hj:j=0∨j=1:=by omega
    rcases hj with rfl|rfl
    · simp [blockOf,he] at h
    · exact (labelEquiv n).symm.injective (by simp [he,midC])

theorem portSet_card_mid {n : ℕ} (Y : CoverData n) (S : Finset (Label n))
    (i : Fin 4) (h : i=1∨i=2) (hi : rootLabel Y i∈S) :
    (portSet Y S i).card=1 := by
  classical
  have he : portSet Y S i = {rootLabel Y i} := by
    ext x
    constructor
    · intro hx
      have hb := portSet_block Y S hx
      rcases h with rfl|rfl
      · simpa [rootLabel] using midB_only_block hb
      · simpa [rootLabel] using midC_only_block hb
    · intro hx
      rw [Finset.mem_singleton] at hx
      subst x
      exact (mem_portSet Y S i _).mpr (attachRel_refl hi)
  rw [he,Finset.card_singleton]

theorem portEval_eq_card {n : ℕ} (Y : CoverData n) (S : Finset (Label n))
    (i : Fin 4) (hi : rootLabel Y i∈S) :
    ((portSet Y S i).card : ℚ) = portEval Y i (S ∩ privateBlock Y i) := by
  classical
  fin_cases i
  · change ((portSet Y S 0).card : ℚ) = portEval Y 0 (S ∩ privateBlock Y 0)
    change rootLabel Y 0∈S at hi
    rw [portSet_card_left]
    simp only [portEval,if_pos rfl]
    congr 2
    ext x
    simp only [Finset.mem_union,Finset.mem_singleton,mem_leftRetained,mem_preKeep,
      Finset.mem_inter,privateBlock,if_pos rfl,Finset.mem_map]
    constructor
    · intro hx
      by_cases he:x=Y.root
      · exact Or.inl he
      · refine Or.inr ⟨hx,?_⟩
        change leftLabel x ∈ ((Finset.univ : Finset (Fin n)) \ {Y.root}).map (leftEmb n)
        exact Finset.mem_map.mpr ⟨x,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,by simpa using he⟩,rfl⟩
    · rintro (rfl|⟨hx,_⟩)
      · simpa [rootLabel] using hi
      · exact hx
  · change ((portSet Y S 1).card : ℚ) = portEval Y 1 (S ∩ privateBlock Y 1)
    change rootLabel Y 1∈S at hi
    rw [portSet_card_mid Y S 1 (Or.inl rfl) hi]
    norm_num [portEval]
  · change ((portSet Y S 2).card : ℚ) = portEval Y 2 (S ∩ privateBlock Y 2)
    change rootLabel Y 2∈S at hi
    rw [portSet_card_mid Y S 2 (Or.inr rfl) hi]
    norm_num [portEval]
  · change ((portSet Y S 3).card : ℚ) = portEval Y 3 (S ∩ privateBlock Y 3)
    change rootLabel Y 3∈S at hi
    rw [portSet_card_right]
    simp only [portEval,show (3:Fin 4)≠0 by decide,if_neg,if_pos rfl]
    congr 2
    ext x
    simp only [Finset.mem_union,Finset.mem_singleton,mem_rightRetained,mem_preKeep,
      Finset.mem_inter,privateBlock,show (3:Fin 4)≠0 by decide,if_neg,if_pos rfl,Finset.mem_map]
    constructor
    · intro hx
      by_cases he:x=Y.root
      · exact Or.inl he
      · refine Or.inr ⟨hx,?_⟩
        change rightLabel x ∈ ((Finset.univ : Finset (Fin n)) \ {Y.root}).map (rightEmb n)
        exact Finset.mem_map.mpr ⟨x,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,by simpa using he⟩,rfl⟩
    · rintro (rfl|⟨hx,_⟩)
      · simpa [rootLabel] using hi
      · exact hx

#print axioms coreKeep_eq_iff
#print axioms avg_map_preKeep
#print axioms avg_portEval
#print axioms portEval_eq_card
end Q810.Counterexample
