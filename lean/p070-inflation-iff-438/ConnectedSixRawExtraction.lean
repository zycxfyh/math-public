/-
  P070 actual vertex profiles extracted from the same native partition.
  UNCOMPILED. No supplied label-system premise remains in the terminal iff.
-/
import ConnectedSixRawFragments
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Perm

namespace ConnectedSix
universe u
noncomputable section
open Classical
open scoped BigOperators
variable {V : Type u} {S : SimpleGraph V} (O : EdgeOrder S)

def skeletonPort (v : V) (w : S.neighborSet v) : S.edgeSet :=
  ⟨Sym2.mk v w.val,w.property⟩

theorem skeletonPort_inj (v : V) : Function.Injective (skeletonPort (S:=S) v) := by
  intro w x h
  have he := congrArg Subtype.val h
  change Sym2.mk v w.val = Sym2.mk v x.val at he
  rcases Sym2.eq_iff.mp he with ⟨_,h⟩|⟨h,_⟩
  · exact Subtype.ext h
  · exact False.elim (S.ne_of_adj x.property h)

theorem port_order_cases (v : V) (w : S.neighborSet v) :
    O.pair (skeletonPort v w)=(v,w.val) ∨
      O.pair (skeletonPort v w)=(w.val,v) :=
  Sym2.mk_eq_mk_iff.mp (O.correct (skeletonPort v w))

def attachID (v : V) (w : S.neighborSet v) : RawID (S:=S) := by
  classical
  exact let e := skeletonPort v w
        (e,if (O.pair e).1=v then 20 else 21)

@[simp] theorem attachID_block (v : V) (w : S.neighborSet v) :
    (attachID O v w).1=skeletonPort v w := rfl

theorem attachID_index (v : V) (w : S.neighborSet v) :
    (attachID O v w).2=20 ∨ (attachID O v w).2=21 := by
  classical
  change (if (O.pair (skeletonPort v w)).1=v then (20:Fin 22) else 21)=20 ∨
    (if (O.pair (skeletonPort v w)).1=v then (20:Fin 22) else 21)=21
  by_cases h : (O.pair (skeletonPort v w)).1=v <;> simp [h]

theorem attachID_anchor (v : V) (w : S.neighborSet v) :
    rawAnchor O (attachID O v w)=some v := by
  classical
  rcases port_order_cases O v w with h|h
  · have h₁ : (O.pair (skeletonPort v w)).1=v := congrArg Prod.fst h
    simp [rawAnchor,attachID,h₁]
  · have h₁ : (O.pair (skeletonPort v w)).1=w.val := congrArg Prod.fst h
    have h₂ : (O.pair (skeletonPort v w)).2=v := congrArg Prod.snd h
    have hn : w.val≠v := (S.ne_of_adj w.property).symm
    simp [rawAnchor,attachID,h₁,h₂,hn]

theorem same_anchor_block_unique {z w : RawID (S:=S)} {v : V}
    (he : z.1=w.1) (hz : rawAnchor O z=some v) (hw : rawAnchor O w=some v) : z=w := by
  rcases z with ⟨e,i⟩
  rcases w with ⟨f,j⟩
  change e=f at he
  subst f
  rcases (anchor_some_iff O _ v).mp hz with ⟨rfl,ha⟩|⟨rfl,ha⟩ <;>
    rcases (anchor_some_iff O _ v).mp hw with ⟨rfl,hb⟩|⟨rfl,hb⟩
  · rfl
  · exact False.elim (O.ne S e (ha.trans hb.symm))
  · exact False.elim (O.ne S e (hb.trans ha.symm))
  · rfl

/-- The actual three neighbors account for all and only attachments at v. -/
theorem attachID_surj_anchor (v : V) (z : RawID (S:=S)) (h : rawAnchor O z=some v) :
    ∃ w : S.neighborSet v, attachID O v w=z := by
  rcases (anchor_some_iff O z v).mp h with ⟨hi,hv⟩|⟨hi,hv⟩
  · let w : S.neighborSet v := ⟨(O.pair z.1).2,hv ▸ O.adj S z.1⟩
    have he : skeletonPort v w=z.1 := by
      apply Subtype.ext
      change Sym2.mk v (O.pair z.1).2=z.1.val
      rw [← hv,O.correct]
    exact ⟨w,same_anchor_block_unique O he (attachID_anchor O v w) h⟩
  · let w : S.neighborSet v := ⟨(O.pair z.1).1,hv ▸ (O.adj S z.1).symm⟩
    have he : skeletonPort v w=z.1 := by
      apply Subtype.ext
      change Sym2.mk v (O.pair z.1).1=z.1.val
      rw [← hv,Sym2.eq_swap,O.correct]
    exact ⟨w,same_anchor_block_unique O he (attachID_anchor O v w) h⟩

theorem reversed_port_blocks (v w : V) (h : S.Adj v w) :
    (attachID O v ⟨w,h⟩).1=(attachID O w ⟨v,h.symm⟩).1 :=
  Subtype.ext Sym2.eq_swap

namespace RawPartition
variable {O} (M : RawPartition O)

def actualLabel (v : V) (w : S.neighborSet v) : Fin 6 :=
  M.rawLabel (attachID O v w)

theorem actualLabel_ne_one (v : V) (w : S.neighborSet v) : M.actualLabel v w≠1 := by
  rw [actualLabel,M.rawLabel_on_port _ (attachID_index O v w)]
  exact M.label_not_one _ _ _

theorem actualLabel_pair (v w : V) (h : S.Adj v w) :
    AllowedPair (M.actualLabel v ⟨w,h⟩) (M.actualLabel w ⟨v,h.symm⟩) := by
  have hb := reversed_port_blocks O v w h
  have hL := attachID_index O v (⟨w,h⟩ : S.neighborSet v)
  have hR := attachID_index O w (⟨v,h.symm⟩ : S.neighborSet w)
  have hn : (attachID O v ⟨w,h⟩).2≠(attachID O w ⟨v,h.symm⟩).2 := by
    intro he
    have he' : attachID O v ⟨w,h⟩=attachID O w ⟨v,h.symm⟩ := Prod.ext hb he
    have hv := attachID_anchor O v (⟨w,h⟩ : S.neighborSet v)
    rw [he',attachID_anchor] at hv
    exact S.ne_of_adj h (Option.some.inj hv).symm
  exact M.rawLabel_pair_of_distinct hb hL hR hn

/-- One attachment plus its entire internal fragment, exactly the share
    of a partition fibre in the corresponding block. -/
def portPiece (z : RawID (S:=S)) : Finset (RawID (S:=S)) := by
  classical
  exact insert z (M.fragment z.1 z.2)

theorem portPiece_same_block (z u : RawID (S:=S)) (h : u∈M.portPiece z) : u.1=z.1 := by
  classical
  rcases Finset.mem_insert.mp h with rfl|h
  · rfl
  · exact ((M.mem_fragment _ _ _).mp h).1

theorem portPiece_same_key (z u : RawID (S:=S)) (h : u∈M.portPiece z) : M.key u=M.key z := by
  classical
  rcases Finset.mem_insert.mp h with rfl|h
  · rfl
  · exact ((M.mem_fragment _ _ _).mp h).2.2

theorem portPiece_card (z : RawID (S:=S)) (ht : z.2=20∨z.2=21) :
    (M.portPiece z).card=(M.labelFin z.1 z.2 ht).val+1 := by
  classical
  have hn : z∉M.fragment z.1 z.2 := by
    intro h
    have hi := ((M.mem_fragment _ _ _).mp h).2.1
    change z.2.val<20 at hi
    rcases ht with he|he <;> rw [he] at hi <;> omega
  rw [labelFin_val]
  unfold portPiece
  exact Finset.card_insert_of_notMem hn

theorem mem_piece_of_same_block_key {z u : RawID (S:=S)}
    (ht : z.2=20∨z.2=21) (he : u.1=z.1) (hk : M.key u=M.key z) :
    u∈M.portPiece z := by
  classical
  by_cases hi : u.2.val<20
  · exact Finset.mem_insert_of_mem ((M.mem_fragment _ _ _).mpr ⟨he,hi,hk⟩)
  · rcases z with ⟨e,i⟩
    rcases u with ⟨f,j⟩
    change f=e at he
    subst f
    change ¬ j.val<20 at hi
    have hti : j=20∨j=21 := by
      have hbound := j.isLt
      by_cases h : j.val=20
      · exact .inl (Fin.ext h)
      · exact .inr (Fin.ext (by omega))
    change i=20∨i=21 at ht
    rcases ht with rfl|rfl <;> rcases hti with rfl|rfl
    · exact Finset.mem_insert_self _ _
    · exact False.elim (M.attachment_keys_ne e hk.symm)
    · exact False.elim (M.attachment_keys_ne e hk)
    · exact Finset.mem_insert_self _ _

/-- For the actual three neighbor ports, the group of attachments in a common
    partition piece has exactly six edges, not just a modular residue. -/
theorem actual_group_sum (v : V) (slot : Fin 3 ≃ S.neighborSet v) (j : Fin 3) :
    (∑ i ∈ Finset.univ.filter (fun i =>
      M.key (attachID O v (slot i))=M.key (attachID O v (slot j))),
        ((M.actualLabel v (slot i)).val+1))=6 := by
  classical
  let z (i : Fin 3) := attachID O v (slot i)
  let T := Finset.univ.filter (fun i : Fin 3 => M.key (z i)=M.key (z j))
  have hunion : T.biUnion (fun i => M.portPiece (z i))=M.fibreSet (M.key (z j)) := by
    ext u
    constructor
    · rintro h
      obtain ⟨i,hi,hm⟩ := Finset.mem_biUnion.mp h
      have hk := (Finset.mem_filter.mp hi).2
      exact (M.mem_fibreSet _ _).mpr ((M.portPiece_same_key _ _ hm).trans hk)
    · intro h
      have hk := (M.mem_fibreSet _ _).mp h
      obtain ⟨w,hw,he,ha⟩ := M.local_anchor_of_anchored hk (attachID_anchor O v (slot j))
      obtain ⟨x,hx⟩ := attachID_surj_anchor O v w ha
      let i := slot.symm x
      have hi : z i=w := by simp [z,i,hx]
      refine Finset.mem_biUnion.mpr ⟨i,?_,?_⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [hi,hw,hk]⟩
      · rw [hi]
        have ht : w.2=20∨w.2=21 := by rw [← hx]; exact attachID_index O v x
        exact M.mem_piece_of_same_block_key ht he.symm hw.symm
  have hd : (↑T : Set (Fin 3)).PairwiseDisjoint (fun i => M.portPiece (z i)) := by
    intro i hi k hk hik
    apply Finset.disjoint_left.mpr
    intro u hu hv
    apply hik
    apply slot.injective
    apply skeletonPort_inj v
    exact (M.portPiece_same_block _ _ hu).symm.trans (M.portPiece_same_block _ _ hv)
  have hc := Finset.card_biUnion hd
  rw [hunion,M.fibreSet_card] at hc
  change (∑ i ∈ T, ((M.actualLabel v (slot i)).val+1))=6
  calc
    _ = ∑ i ∈ T, (M.portPiece (z i)).card := by
      apply Finset.sum_congr rfl
      intro i hi
      change (M.rawLabel (z i)).val+1=(M.portPiece (z i)).card
      rw [M.rawLabel_on_port _ (attachID_index O v (slot i))]
      exact (M.portPiece_card (z i) (attachID_index O v (slot i))).symm
    _ = 6 := hc.symm

end RawPartition

/-- Encode only the equality classes of three actual partition keys. -/
def groupCode {P : Type u} [DecidableEq P] (f : Fin 3 → P) (i : Fin 3) : Fin 3 :=
  if f i=f 0 then 0 else if f i=f 1 then 1 else 2

theorem groupCode_value {P : Type u} [DecidableEq P] (f : Fin 3 → P) (i : Fin 3) :
    f (groupCode f i)=f i := by
  unfold groupCode
  split_ifs with h₀ h₁
  · exact h₀.symm
  · exact h₁.symm
  · fin_cases i <;> simp_all

theorem groupCode_eq_iff {P : Type u} [DecidableEq P] (f : Fin 3→P) (i j : Fin 3) :
    groupCode f i=groupCode f j ↔ f i=f j := by
  constructor
  · intro h
    simpa only [groupCode_value] using congrArg f h
  · intro h
    simp [groupCode,h]

/-- Three actual attachments may form one group, a pair and a singleton,
    or three singletons. Separate the group geometry from the small label check. -/
def GroupWeights (a b c : ℕ) : Prop :=
  a+b+c=6 ∨ (a+b=6 ∧ c=6) ∨ (a+c=6 ∧ b=6) ∨
    (b+c=6 ∧ a=6) ∨ (a=6 ∧ b=6 ∧ c=6)

instance (a b c : ℕ) : Decidable (GroupWeights a b c) := by
  unfold GroupWeights
  infer_instance

theorem group_weights (f : Fin 3→Fin 6) (g : Fin 3→Fin 3)
    (h : ∀ j, (∑ i ∈ Finset.univ.filter (fun i => g i=g j), ((f i).val+1))=6) :
    GroupWeights ((f 0).val+1) ((f 1).val+1) ((f 2).val+1) := by
  have hsum (j : Fin 3) :
      (if g 0=g j then (f 0).val+1 else 0)+
      ((if g 1=g j then (f 1).val+1 else 0)+
      (if g 2=g j then (f 2).val+1 else 0))=6 := by
    simpa [Finset.sum_filter,Fin.sum_univ_succ] using h j
  have h₀ := hsum 0
  have h₁ := hsum 1
  have h₂ := hsum 2
  unfold GroupWeights
  by_cases h01 : g 0=g 1 <;> by_cases h02 : g 0=g 2 <;> by_cases h12 : g 1=g 2
  all_goals
    simp [h01,h02,h12,eq_comm] at h₀ h₁ h₂
    omega

/- Only 6^3=216 possible label triples remain after the exact grouping
    reduction above; the checked conclusion gives a real slot permutation. -/
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem grouped_weights_profile_vec (a : Fin 6) :
    ∀ b c : Fin 6, a≠1 → b≠1 → c≠1 →
      GroupWeights (a.val+1) (b.val+1) (c.val+1) →
      ∃ t : Fin 4, ∃ p : Equiv.Perm (Fin 3), ∀ i, (![a,b,c] : Fin 3→Fin 6) (p i)=profile t i := by
  letI : Fintype (Equiv.Perm (Fin 3)) := fintypePerm
  fin_cases a <;> decide

theorem grouped_weights_profile :
    ∀ f : Fin 3→Fin 6, (∀ i, f i≠1) →
      GroupWeights ((f 0).val+1) ((f 1).val+1) ((f 2).val+1) →
      ∃ t : Fin 4, ∃ p : Equiv.Perm (Fin 3), ∀ i, f (p i)=profile t i := by
  intro f hf hg
  have he : f = ![f 0,f 1,f 2] := by
    funext i
    fin_cases i <;> rfl
  obtain ⟨t,p,hp⟩ := grouped_weights_profile_vec (f 0) (f 1) (f 2) (hf 0) (hf 1) (hf 2) hg
  exact ⟨t,p,fun i => (congrFun he (p i)).trans (hp i)⟩

theorem group_profile (f : Fin 3→Fin 6) (g : Fin 3→Fin 3)
    (h1 : ∀ i, f i≠1)
    (h : ∀ j, (∑ i ∈ Finset.univ.filter (fun i => g i=g j), ((f i).val+1))=6) :
    ∃ t : Fin 4, ∃ p : Equiv.Perm (Fin 3), ∀ i, f (p i)=profile t i :=
  grouped_weights_profile f h1 (group_weights f g h)

namespace RawPartition
variable {O} (M : RawPartition O)
variable [Fintype V] [DecidableRel S.Adj]

theorem extracted_vertex_profiles (hd : ∀ v, S.degree v=3) :
    ∀ v : V, ∃ t : Fin 4, ∃ slot : Fin 3 ≃ S.neighborSet v,
      ∀ i, M.actualLabel v (slot i)=profile t i := by
  classical
  intro v
  have hc : Fintype.card (S.neighborSet v)=3 := by
    rw [SimpleGraph.card_neighborSet_eq_degree,hd]
  let slot : Fin 3 ≃ S.neighborSet v := (Fintype.equivFinOfCardEq hc).symm
  let f (i : Fin 3) := M.actualLabel v (slot i)
  let k (i : Fin 3) := M.key (attachID O v (slot i))
  let g := groupCode k
  have hgroup (j : Fin 3) :
      (∑ i ∈ Finset.univ.filter (fun i => g i=g j), ((f i).val+1))=6 := by
    simp_rw [g,groupCode_eq_iff,k,f]
    exact M.actual_group_sum v slot j
  obtain ⟨t,p,h⟩ := group_profile f g (fun i => M.actualLabel_ne_one v (slot i)) hgroup
  exact ⟨t,p.trans slot,h⟩

/- The actual arbitrary native connected six-edge partition forces S to be
    bipartite. Every label, profile, and slot is extracted from M.f. -/
include M in theorem partition_forces_bipartite (hd : ∀ v, S.degree v=3) : S.IsBipartite := by
  classical
  choose typ slot hprofile using M.extracted_vertex_profiles hd
  exact label_system_bipartite S M.actualLabel slot typ hprofile M.actualLabel_pair

end RawPartition

/-- Exact original Lemmas 6.1–6.2 necessity on the raw construction,
    without requiring a prespecified coloring. -/
theorem raw_cubic_partition_necessary [Fintype V] [DecidableRel S.Adj]
    (hd : ∀ v, S.degree v=3) :
    HasConnectedSixPartition (rawInflation S O) → S.IsBipartite := by
  rintro ⟨P,f,hf⟩
  let M : RawPartition O := ⟨P,f,hf⟩
  exact M.partition_forces_bipartite hd

/-- Full original-facing iff: both directions concern the same color-
    independent graph G(S), with arbitrary endpoint order. -/
theorem raw_cubic_partition_iff [Fintype V] [DecidableRel S.Adj]
    (hd : ∀ v, S.degree v=3) :
    HasConnectedSixPartition (rawInflation S O) ↔ S.IsBipartite :=
  ⟨raw_cubic_partition_necessary O hd,fun h => raw_cubic_bipartite_sufficient S O h hd⟩

-- #print axioms RawPartition.same_key_anchor
-- #print axioms RawPartition.local_anchor_of_anchored
-- #print axioms RawPartition.closed_card_dvd
-- #print axioms RawPartition.fragment_mod
-- #print axioms RawPartition.not_both_unit_fragments
-- #print axioms RawPartition.actual_group_sum
-- #print axioms group_weights
-- #print axioms grouped_weights_profile
-- #print axioms group_profile
-- #print axioms RawPartition.extracted_vertex_profiles
-- #print axioms raw_cubic_partition_necessary
-- #print axioms raw_cubic_partition_iff

end
end ConnectedSix
