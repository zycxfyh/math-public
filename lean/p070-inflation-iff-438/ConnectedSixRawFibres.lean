/-
  P070 native extraction candidate, UNCOMPILED.
  Pull the actual native connected six-edge partition to raw edge IDs.
  Only native line graph / walk / simple path connectivity is used.
-/
import ConnectedSixRawInflation
import ConnectedSixLabelPotential
import Mathlib.Combinatorics.SimpleGraph.Paths

namespace ConnectedSix
universe u
noncomputable section
open Classical
variable {V : Type u} {S : SimpleGraph V} (O : EdgeOrder S)
abbrev RawID := S.edgeSet × Fin 22

def rawAnchor (z : RawID (S:=S)) : Option V :=
  if z.2=20 then some (O.pair z.1).1
  else if z.2=21 then some (O.pair z.1).2 else none

theorem anchor_none_iff (z : RawID (S:=S)) :
    rawAnchor O z=none ↔ z.2.val<20 := by
  rcases z with ⟨e,i⟩
  unfold rawAnchor
  fin_cases i <;> simp

theorem anchor_some_iff (z : RawID (S:=S)) (v : V) :
    rawAnchor O z=some v ↔
      (z.2=20 ∧ (O.pair z.1).1=v) ∨ (z.2=21 ∧ (O.pair z.1).2=v) := by
  rcases z with ⟨e,i⟩
  unfold rawAnchor
  fin_cases i <;> simp

theorem raw_skeleton_mem (z : RawID (S:=S)) (v : V) :
    Sum.inl v ∈ rawEdge S O z ↔ rawAnchor O z=some v := by
  rcases z with ⟨e,i⟩
  fin_cases i <;> simp [rawEdge,rawVertex,rawAnchor,ends,Sym2.mem_iff,eq_comm]

theorem raw_internal_mem (z : RawID (S:=S)) (e : S.edgeSet) (i : Fin 14)
    (h : Sum.inr (e,i) ∈ rawEdge S O z) : z.1=e := by
  rw [rawEdge,Sym2.mem_iff] at h
  rcases h with h|h
  all_goals
    unfold rawVertex at h
    split_ifs at h <;> simp_all

def RawMeet (z w : RawID (S:=S)) : Prop :=
  ∃ v : RawVertex S, v ∈ rawEdge S O z ∧ v ∈ rawEdge S O w

theorem rawMeet_cases {z w : RawID (S:=S)} (h : RawMeet O z w) :
    (z.1=w.1 ∧ Touch z.2 w.2) ∨
      ∃ v, rawAnchor O z=some v ∧ rawAnchor O w=some v := by
  obtain ⟨v,hz,hw⟩ := h
  rcases v with v|⟨e,i⟩
  · exact .inr ⟨v,(raw_skeleton_mem O _ _).mp hz,(raw_skeleton_mem O _ _).mp hw⟩
  · have he := (raw_internal_mem O z e i hz).trans (raw_internal_mem O w e i hw).symm
    rcases z with ⟨z,i'⟩
    rcases w with ⟨w,j'⟩
    change z=w at he
    subst w
    refine .inl ⟨rfl,?_⟩
    rw [rawEdge,Sym2.mem_iff] at hz hw
    unfold Touch
    rcases hz with ha|ha <;> rcases hw with hb|hb
    · exact .inl (rawVertex_inj S O z (ha.symm.trans hb))
    · exact .inr (.inl (rawVertex_inj S O z (ha.symm.trans hb)))
    · exact .inr (.inr (.inl (rawVertex_inj S O z (ha.symm.trans hb))))
    · exact .inr (.inr (.inr (rawVertex_inj S O z (ha.symm.trans hb))))

theorem rawMeet_same_block {e : S.edgeSet} {i j : Fin 22}
    (h : RawMeet O (e,i) (e,j)) : Touch i j := by
  obtain ⟨v,hz,hw⟩ := h
  rw [rawEdge,Sym2.mem_iff] at hz hw
  unfold Touch
  rcases hz with ha|ha <;> rcases hw with hb|hb
  · exact .inl (rawVertex_inj S O e (ha.symm.trans hb))
  · exact .inr (.inl (rawVertex_inj S O e (ha.symm.trans hb)))
  · exact .inr (.inr (.inl (rawVertex_inj S O e (ha.symm.trans hb))))
  · exact .inr (.inr (.inr (rawVertex_inj S O e (ha.symm.trans hb))))

def vertexHeight (v : V) (z : RawID (S:=S)) : ℕ := by
  classical
  exact if (O.pair z.1).1=v then localHeight z.2
    else if (O.pair z.1).2=v then 6-localHeight z.2 else 6

theorem height_anchor {z : RawID (S:=S)} {x : V} (v : V)
    (h : rawAnchor O z=some x) :
    vertexHeight O v z=if x=v then 0 else 6 := by
  classical
  have hne := O.ne S z.1
  rcases (anchor_some_iff O z x).mp h with ⟨hi,hx⟩|⟨hi,hx⟩
  · by_cases hv : x=v
    · simp [vertexHeight,hi,hx,hv,localHeight_left]
    · by_cases hb : (O.pair z.1).2=v <;>
        simp [vertexHeight,hi,hx,hv,hb,localHeight_left]
  · by_cases hv : x=v
    · have hleft : (O.pair z.1).1≠v := by simpa [hx,hv] using hne
      simp [vertexHeight,hi,hx,hv,hleft,localHeight_right]
    · by_cases ha : (O.pair z.1).1=v <;>
        simp [vertexHeight,hi,hx,hv,ha,localHeight_right]

theorem height_meet (v : V) {z w : RawID (S:=S)} (h : RawMeet O z w) :
    vertexHeight O v z≤vertexHeight O v w+1 ∧
    vertexHeight O v w≤vertexHeight O v z+1 := by
  classical
  rcases rawMeet_cases O h with ⟨he,ht⟩|⟨a,ha,hb⟩
  · rcases z with ⟨e,i⟩
    rcases w with ⟨f,j⟩
    change e=f at he
    subst f
    have hh := localHeight_touch i j ht
    have hi := localHeight_le i
    have hj := localHeight_le j
    unfold vertexHeight
    dsimp
    split_ifs <;> omega
  · rw [height_anchor O v ha,height_anchor O v hb]
    omega

/-- This record is exactly the native partition witness, not an independent
    assumption on labels or abstract connectivity. -/
structure RawPartition (O : EdgeOrder S) where
  P : Type u
  f : P × Fin 6 ≃ (rawInflation S O).edgeSet
  connected : ∀ p : P,
    ((rawInflation S O).lineGraph.induce (Set.range (fun i : Fin 6 => f (p,i)))).Connected

namespace RawPartition
variable {O} (M : RawPartition O)

def ids : M.P × Fin 6 ≃ RawID (S:=S) :=
  M.f.trans (rawEdgeEquiv S O).symm

def key (z : RawID (S:=S)) : M.P := (M.ids.symm z).1

@[simp] theorem key_ids (p : M.P) (i : Fin 6) : M.key (M.ids (p,i))=p := by
  simp [key]

theorem ids_of_key (z : RawID (S:=S)) : ∃ i : Fin 6, M.ids (M.key z,i)=z := by
  exact ⟨(M.ids.symm z).2,M.ids.apply_symm_apply z⟩

def partGraph (p : M.P) : SimpleGraph (Fin 6) :=
  (rawInflation S O).lineGraph.comap (fun i : Fin 6 => M.f (p,i))

def partIso (p : M.P) :
    M.partGraph p ≃g
      (rawInflation S O).lineGraph.induce (Set.range (fun i : Fin 6 => M.f (p,i))) where
  __ := Equiv.ofInjective (fun i : Fin 6 => M.f (p,i))
    (fun _ _ h => congrArg Prod.snd (M.f.injective h))
  map_rel_iff' := by intros; rfl

theorem partConnected (p : M.P) : (M.partGraph p).Connected :=
  ((M.partIso p).connected_iff).mpr (M.connected p)

theorem partAdj_meet {p : M.P} {i j : Fin 6} (h : (M.partGraph p).Adj i j) :
    RawMeet O (M.ids (p,i)) (M.ids (p,j)) := by
  change (rawInflation S O).lineGraph.Adj (M.f (p,i)) (M.f (p,j)) at h
  obtain ⟨_,v,hv,hw⟩ := SimpleGraph.lineGraph_adj_iff_exists.mp h
  have he (k : Fin 6) : rawEdge S O (M.ids (p,k))=(M.f (p,k)).val :=
    congrArg Subtype.val ((rawEdgeEquiv S O).apply_symm_apply (M.f (p,k)))
  exact ⟨v,by rw [he]; exact hv,by rw [he]; exact hw⟩

theorem walk_height (p : M.P) (v : V) {i j : Fin 6} (w : (M.partGraph p).Walk i j) :
    vertexHeight O v (M.ids (p,j))≤vertexHeight O v (M.ids (p,i))+w.length := by
  induction w with
  | nil => simp
  | @cons a b c h q ih =>
    have hs := (height_meet O v (M.partAdj_meet h)).2
    simp only [SimpleGraph.Walk.length_cons]
    omega

/-- Two attachments in one six-edge connected piece really have the same
    skeleton anchor, not merely a common abstract color. -/
theorem same_key_anchor {z w : RawID (S:=S)} {a b : V}
    (hk : M.key z=M.key w) (ha : rawAnchor O z=some a)
    (hb : rawAnchor O w=some b) : a=b := by
  classical
  by_contra hne
  obtain ⟨i,hi⟩ := M.ids_of_key z
  obtain ⟨j,hj⟩ := M.ids_of_key w
  rw [← hk] at hj
  obtain ⟨q,hq⟩ := (M.partConnected (M.key z)).exists_isPath i j
  have hlen := hq.length_lt
  have hh := M.walk_height (M.key z) a q
  rw [hi,hj,height_anchor O a ha,height_anchor O a hb,if_pos rfl,if_neg (Ne.symm hne)] at hh
  simp only [Fintype.card_fin] at hlen
  omega

/-- Propagate an invariant along the actual native connected part. -/
theorem walk_propagate (p : M.P) (R : RawID (S:=S)→Prop)
    (step : ∀ z w, M.key z=p → M.key w=p → RawMeet O z w → R z → R w)
    {i j : Fin 6} (q : (M.partGraph p).Walk i j) :
    R (M.ids (p,i)) → R (M.ids (p,j)) := by
  induction q with
  | nil => exact id
  | cons h q ih =>
    intro hz
    exact ih (step _ _ (M.key_ids _ _) (M.key_ids _ _) (M.partAdj_meet h) hz)

theorem propagate (p : M.P) (R : RawID (S:=S)→Prop)
    (step : ∀ z w, M.key z=p → M.key w=p → RawMeet O z w → R z → R w)
    {z w : RawID (S:=S)} (hz : M.key z=p) (hw : M.key w=p)
    (h : R z) : R w := by
  obtain ⟨i,hi⟩ := M.ids_of_key z
  obtain ⟨j,hj⟩ := M.ids_of_key w
  rw [hz] at hi
  rw [hw] at hj
  obtain ⟨q⟩ := M.partConnected p i j
  have h' : R (M.ids (p,i)) := by rw [hi]; exact h
  simpa only [hj] using M.walk_propagate p R step q h'

theorem sameBlock_of_no_local_anchor {p : M.P} {e : S.edgeSet}
    (hno : ∀ z, M.key z=p → z.1=e → rawAnchor O z=none)
    {z w : RawID (S:=S)} (hz : M.key z=p) (hw : M.key w=p)
    (he : z.1=e) : w.1=e := by
  apply M.propagate p (fun z => z.1=e) _ hz hw he
  intro a b ha hb hm h
  rcases rawMeet_cases O hm with ⟨hblock,_⟩|⟨v,hav,_⟩
  · exact hblock.symm.trans h
  · rw [hno a ha h] at hav
    contradiction

/-- In a part anchored somewhere, every block occurring in it supplies its
    own attachment to that same part. -/
theorem local_anchor_of_anchored {z w : RawID (S:=S)} {a : V}
    (hk : M.key z=M.key w) (ha : rawAnchor O w=some a) :
    ∃ u : RawID (S:=S), M.key u=M.key z ∧ u.1=z.1 ∧ rawAnchor O u=some a := by
  classical
  by_contra hn
  push_neg at hn
  have hno (u : RawID (S:=S)) (hu : M.key u=M.key z) (he : u.1=z.1) :
      rawAnchor O u=none := by
    cases h : rawAnchor O u with
    | none => rfl
    | some b =>
      have hab := M.same_key_anchor (hu.trans hk) h ha
      exact False.elim (hn u hu he (by simpa [hab] using h))
  have he := M.sameBlock_of_no_local_anchor hno rfl hk.symm rfl
  rw [hno w hk.symm he] at ha
  contradiction

theorem same_key_has_neighbor {z w : RawID (S:=S)}
    (hk : M.key z=M.key w) (hne : z≠w) :
    ∃ u : RawID (S:=S), M.key u=M.key z ∧ z≠u ∧ RawMeet O z u := by
  classical
  obtain ⟨i,hi⟩ := M.ids_of_key z
  obtain ⟨j,hj⟩ := M.ids_of_key w
  rw [← hk] at hj
  have hij : i≠j := fun h => hne (hi.symm.trans ((congrArg (fun k => M.ids (M.key z,k)) h).trans hj))
  obtain ⟨q⟩ := M.partConnected (M.key z) i j
  cases q with
  | nil => exact False.elim (hij rfl)
  | @cons a b c h q =>
    have hn : M.ids (M.key z,i)≠M.ids (M.key z,b) := by
      intro he
      have h' : i=b := congrArg Prod.snd (M.ids.injective he)
      exact (M.partGraph (M.key z)).ne_of_adj h h'
    refine ⟨M.ids (M.key z,b),M.key_ids _ _,?_,?_⟩
    · simpa only [hi] using hn
    · simpa only [hi] using M.partAdj_meet h

end RawPartition
end
end ConnectedSix
