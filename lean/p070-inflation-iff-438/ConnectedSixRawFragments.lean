/-
  P070 exact fragments and modular obstruction, UNCOMPILED.
  No supplied local labels: all fragment counts are extracted from M.f.
-/
import ConnectedSixRawFibres

namespace ConnectedSix
universe u
noncomputable section
open Classical
variable {V : Type u} {S : SimpleGraph V} {O : EdgeOrder S}

def prefixIDs (e : S.edgeSet) (n : ℕ) (hn : n≤22) : Finset (RawID (S:=S)) := by
  classical
  exact Finset.univ.image (fun i : Fin n => (e,(⟨i.val,by omega⟩ : Fin 22)))

theorem mem_prefixIDs (e : S.edgeSet) (n : ℕ) (hn : n≤22) (z : RawID (S:=S)) :
    z ∈ prefixIDs e n hn ↔ z.1=e ∧ z.2.val<n := by
  classical
  constructor
  · rintro h
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp h
    exact ⟨(congrArg Prod.fst hi).symm,by
      rw [← congrArg (fun x : RawID (S:=S) => x.2.val) hi]
      exact i.isLt⟩
  · rintro ⟨he,hi⟩
    exact Finset.mem_image.mpr ⟨⟨z.2.val,hi⟩,Finset.mem_univ _,
      Prod.ext he.symm (Fin.ext rfl)⟩

theorem card_prefixIDs (e : S.edgeSet) (n : ℕ) (hn : n≤22) :
    (prefixIDs e n hn).card=n := by
  classical
  unfold prefixIDs
  rw [Finset.card_image_of_injective]
  · simp
  · intro i j h
    exact Fin.ext (congrArg (fun x : RawID (S:=S) => x.2.val) h)

abbrev insideIDs (e : S.edgeSet) := prefixIDs e 20 (by decide)
abbrev firstBranch (e : S.edgeSet) := prefixIDs e 10 (by decide)

namespace RawPartition
variable (M : RawPartition O)

def fibreSet (p : M.P) : Finset (RawID (S:=S)) := by
  classical
  exact Finset.univ.image (fun i : Fin 6 => M.ids (p,i))

theorem mem_fibreSet (p : M.P) (z : RawID (S:=S)) : z∈M.fibreSet p ↔ M.key z=p := by
  classical
  constructor
  · rintro h
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    exact M.key_ids p i
  · intro h
    obtain ⟨i,hi⟩ := M.ids_of_key z
    rw [h] at hi
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,hi⟩

theorem fibreSet_card (p : M.P) : (M.fibreSet p).card=6 := by
  classical
  unfold fibreSet
  rw [Finset.card_image_of_injective]
  · simp
  · intro i j h; exact congrArg Prod.snd (M.ids.injective h)

/-- Any set closed under taking the whole actual partition fibre has
    cardinal a multiple of six. The equivalence is explicit. -/
def closedEquiv (T : Finset (RawID (S:=S)))
    (h : ∀ z∈T, ∀ w, M.key w=M.key z → w∈T) :
    T ≃ (T.image M.key) × Fin 6 := by
  classical
  exact {
    toFun := fun z => (⟨M.key z.val,Finset.mem_image.mpr ⟨z.val,z.property,rfl⟩⟩,
      (M.ids.symm z.val).2)
    invFun := fun v => ⟨M.ids (v.1.val,v.2),by
      obtain ⟨z,hz,hk⟩ := Finset.mem_image.mp v.1.property
      exact h z hz _ ((M.key_ids _ _).trans hk.symm)⟩
    left_inv := fun z => Subtype.ext (M.ids.apply_symm_apply z.val)
    right_inv := fun v => by
      apply Prod.ext
      · apply Subtype.ext
        exact M.key_ids _ _
      · change (M.ids.symm (M.ids (v.1.val,v.2))).2 = v.2
        rw [M.ids.symm_apply_apply] }

theorem closed_card_dvd (T : Finset (RawID (S:=S)))
    (h : ∀ z∈T, ∀ w, M.key w=M.key z → w∈T) : 6∣T.card := by
  classical
  have he := Fintype.card_congr (M.closedEquiv T h)
  simp only [Fintype.card_coe,Fintype.card_prod,Fintype.card_fin] at he
  exact ⟨(T.image M.key).card,by omega⟩

def fragment (e : S.edgeSet) (t : Fin 22) : Finset (RawID (S:=S)) := by
  classical
  exact (insideIDs e).filter (fun z => M.key z=M.key (e,t))

theorem mem_fragment (e : S.edgeSet) (t : Fin 22) (z : RawID (S:=S)) :
    z∈M.fragment e t ↔ z.1=e ∧ z.2.val<20 ∧ M.key z=M.key (e,t) := by
  classical
  simp only [fragment,Finset.mem_filter,insideIDs,mem_prefixIDs,and_assoc]

theorem fragment_subset (e : S.edgeSet) (t : Fin 22) :
    M.fragment e t ⊆ insideIDs e := by
  classical
  exact Finset.filter_subset _ _

theorem fragment_card_lt (e : S.edgeSet) (t : Fin 22) (ht : t=20 ∨ t=21) :
    (M.fragment e t).card<6 := by
  classical
  have hn : (e,t)∉M.fragment e t := by
    intro h
    have hi := ((M.mem_fragment e t _).mp h).2.1
    change t.val<20 at hi
    rcases ht with rfl|rfl <;> omega
  have hs : insert (e,t) (M.fragment e t) ⊆ M.fibreSet (M.key (e,t)) := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl|hz
    · exact (M.mem_fibreSet _ _).mpr rfl
    · exact (M.mem_fibreSet _ _).mpr ((M.mem_fragment _ _ _).mp hz).2.2
  have hc := Finset.card_le_card hs
  rw [Finset.card_insert_of_notMem hn,M.fibreSet_card] at hc
  omega

theorem attachment_keys_ne (e : S.edgeSet) : M.key (e,20)≠M.key (e,21) := by
  intro h
  exact O.ne S e (M.same_key_anchor h (by simp [rawAnchor]) (by simp [rawAnchor]))

theorem fragment_disjoint (e : S.edgeSet) :
    Disjoint (M.fragment e 20) (M.fragment e 21) := by
  classical
  apply Finset.disjoint_left.mpr
  intro z h₁ h₂
  exact M.attachment_keys_ne e
    (((M.mem_fragment _ _ _).mp h₁).2.2.symm.trans ((M.mem_fragment _ _ _).mp h₂).2.2)

def leftover (e : S.edgeSet) : Finset (RawID (S:=S)) := by
  classical
  exact insideIDs e \ (M.fragment e 20 ∪ M.fragment e 21)

theorem mem_leftover (e : S.edgeSet) (z : RawID (S:=S)) :
    z∈M.leftover e ↔ z.1=e ∧ z.2.val<20 ∧
      M.key z≠M.key (e,20) ∧ M.key z≠M.key (e,21) := by
  classical
  simp only [leftover,Finset.mem_sdiff,Finset.mem_union,insideIDs,mem_prefixIDs,mem_fragment]
  tauto

theorem leftover_closed (e : S.edgeSet) {z w : RawID (S:=S)}
    (hz : z∈M.leftover e) (hk : M.key w=M.key z) : w∈M.leftover e := by
  classical
  obtain ⟨he,hi,hL,hR⟩ := (M.mem_leftover e z).mp hz
  have hnone (u : RawID (S:=S)) (hu : M.key u=M.key z) (hue : u.1=e) :
      rawAnchor O u=none := by
    rcases u with ⟨a,i'⟩
    change a=e at hue
    subst a
    apply (anchor_none_iff O _).mpr
    by_contra h
    change ¬ i'.val<20 at h
    have h21 : i'=20 ∨ i'=21 := by
      have hb := i'.isLt
      by_cases heq : i'.val=20
      · exact .inl (Fin.ext heq)
      · exact .inr (Fin.ext (by omega))
    rcases h21 with rfl|rfl
    · exact hL hu.symm
    · exact hR hu.symm
  have hwe := M.sameBlock_of_no_local_anchor hnone rfl hk he
  have hwi := (anchor_none_iff O w).mp (hnone w hk hwe)
  exact (M.mem_leftover e w).mpr ⟨hwe,hwi,fun h => hL (hk.symm.trans h),
    fun h => hR (hk.symm.trans h)⟩

theorem leftover_card_add (e : S.edgeSet) :
    (M.leftover e).card+(M.fragment e 20).card+(M.fragment e 21).card=20 := by
  classical
  have hsub : M.fragment e 20 ∪ M.fragment e 21 ⊆ insideIDs e :=
    Finset.union_subset (M.fragment_subset _ _) (M.fragment_subset _ _)
  have h := Finset.card_sdiff_add_card_eq_card hsub
  rw [Finset.card_union_of_disjoint (M.fragment_disjoint e),card_prefixIDs] at h
  change (M.leftover e).card+((M.fragment e 20).card+(M.fragment e 21).card)=20 at h
  omega

theorem fragment_mod (e : S.edgeSet) :
    ((M.fragment e 20).card+(M.fragment e 21).card)%6=2 := by
  have h := M.leftover_card_add e
  obtain ⟨k,hk⟩ := M.closed_card_dvd (M.leftover e)
    (fun _ hz _ he => M.leftover_closed e hz he)
  omega

/-- The unique internal label in a unit fragment actually touches its
    attachment, because the original connected piece has another edge. -/
theorem singleton_fragment_touch (e : S.edgeSet) (t : Fin 22)
    (ht : t=20 ∨ t=21) (hcard : (M.fragment e t).card=1) :
    ∃ i : Fin 22, M.fragment e t={(e,i)} ∧ i.val<20 ∧ Touch t i := by
  classical
  obtain ⟨z,hz⟩ := Finset.card_eq_one.mp hcard
  have hm : z∈M.fragment e t := by rw [hz]; simp
  obtain ⟨he,hi,hk⟩ := (M.mem_fragment e t z).mp hm
  rcases z with ⟨a,i⟩
  change a=e at he
  subst a
  refine ⟨i,hz,hi,?_⟩
  have hne : (e,i)≠(e,t) := by
    intro h
    have h' := congrArg (fun z : RawID (S:=S) => z.2.val) h
    change i.val=t.val at h'
    change i.val<20 at hi
    rcases ht with rfl|rfl <;> omega
  obtain ⟨u,hu,hn,hm⟩ := M.same_key_has_neighbor hk hne
  have h0 : rawAnchor O (e,i)=none := (anchor_none_iff O _).mpr hi
  have hblock : u.1=e := by
    rcases rawMeet_cases O hm with ⟨h,_⟩|⟨v,h,_⟩
    · exact h.symm
    · have hx : (none : Option V)=some v := h0.symm.trans h
      cases hx
  rcases u with ⟨b,j⟩
  change b=e at hblock
  subst b
  have hji : ¬ j.val<20 := by
    intro h
    have hm' : (e,j)∈M.fragment e t :=
      (M.mem_fragment e t _).mpr ⟨rfl,h,hu.trans hk⟩
    rw [hz,Finset.mem_singleton] at hm'
    exact hn hm'.symm
  have h20 : j=20 ∨ j=21 := by
    have hbound := j.isLt
    by_cases h : j.val=20
    · exact .inl (Fin.ext h)
    · exact .inr (Fin.ext (by omega))
  have hjt : j=t := by
    rcases ht with rfl|rfl <;> rcases h20 with rfl|rfl
    · rfl
    · exact False.elim (M.attachment_keys_ne e (hu.trans hk).symm)
    · exact False.elim (M.attachment_keys_ne e (hu.trans hk))
    · rfl
  subst j
  obtain ⟨v,hv,hw⟩ := hm
  exact rawMeet_same_block O ⟨v,hw,hv⟩

def branchLeftover (e : S.edgeSet) : Finset (RawID (S:=S)) := by
  classical
  exact firstBranch e \ (M.fragment e 20 ∪ M.fragment e 21)

theorem branch_mem_iff (e : S.edgeSet) (z : RawID (S:=S)) :
    z∈M.branchLeftover e ↔ z∈M.leftover e ∧ z.2.val<10 := by
  classical
  simp only [branchLeftover,leftover,Finset.mem_sdiff,firstBranch,insideIDs,mem_prefixIDs]
  constructor
  · rintro ⟨⟨he,hi⟩,hn⟩
    exact ⟨⟨⟨he,by omega⟩,hn⟩,hi⟩
  · rintro ⟨⟨⟨he,_⟩,hn⟩,hi⟩
    exact ⟨⟨he,hi⟩,hn⟩

theorem branch_closed_of_units (e : S.edgeSet) (l r : Fin 22)
    (hL : M.fragment e 20={(e,l)}) (hR : M.fragment e 21={(e,r)})
    (hl : l=0∨l=10) (hr : r=9∨r=19)
    {z w : RawID (S:=S)} (hz : z∈M.branchLeftover e) (hk : M.key w=M.key z) :
    w∈M.branchLeftover e := by
  classical
  apply M.propagate (M.key z) (fun u => u∈M.branchLeftover e) _ rfl hk hz
  intro a b ha hb hm hA
  obtain ⟨hA',hAi⟩ := (M.branch_mem_iff e a).mp hA
  have hB := M.leftover_closed e hA' (hb.trans ha.symm)
  have hAblock := ((M.mem_leftover e a).mp hA').1
  have hBblock := ((M.mem_leftover e b).mp hB).1
  rcases a with ⟨a,i⟩
  rcases b with ⟨b,j⟩
  change a=e at hAblock
  change b=e at hBblock
  subst a; subst b
  apply (M.branch_mem_iff e _).mpr
  refine ⟨hB,?_⟩
  by_contra h
  have hB20 := ((M.mem_leftover e (e,j)).mp hB).2.1
  change i.val<10 at hAi
  change ¬ j.val<10 at h
  change j.val<20 at hB20
  have ht := rawMeet_same_block O hm
  have cross := (cross_branch_touch i j hAi (by omega) hB20).mp ht
  have hNA : (e,i)∉M.fragment e 20 ∧ (e,i)∉M.fragment e 21 := by
    simpa [leftover,Finset.mem_sdiff,Finset.mem_union,not_or] using
      (Finset.mem_sdiff.mp hA').2
  have hNB : (e,j)∉M.fragment e 20 ∧ (e,j)∉M.fragment e 21 := by
    simpa [leftover,Finset.mem_sdiff,Finset.mem_union,not_or] using
      (Finset.mem_sdiff.mp hB).2
  rw [hL,hR,Finset.mem_singleton,Finset.mem_singleton] at hNA hNB
  rcases cross with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rcases hl with rfl|rfl
    · exact hNA.1 rfl
    · exact hNB.1 rfl
  · rcases hr with rfl|rfl
    · exact hNA.2 rfl
    · exact hNB.2 rfl

theorem not_both_unit_fragments (e : S.edgeSet) :
    ¬ ((M.fragment e 20).card=1 ∧ (M.fragment e 21).card=1) := by
  classical
  rintro ⟨hL,hR⟩
  obtain ⟨l,hls,hli,hlt⟩ := M.singleton_fragment_touch e 20 (.inl rfl) hL
  obtain ⟨r,hrs,hri,hrt⟩ := M.singleton_fragment_touch e 21 (.inr rfl) hR
  have hl := (attachment_internal_touch_left l hli).mp hlt
  have hr := (attachment_internal_touch_right r hri).mp hrt
  obtain ⟨k,hk⟩ := M.closed_card_dvd (M.branchLeftover e)
    (fun _ hz _ he => M.branch_closed_of_units e l r hls hrs hl hr hz he)
  have hc : (M.branchLeftover e).card +
      (firstBranch e ∩ (M.fragment e 20 ∪ M.fragment e 21)).card=10 := by
    have h := Finset.card_sdiff_add_card_inter (firstBranch e) (M.fragment e 20 ∪ M.fragment e 21)
    rw [card_prefixIDs] at h
    exact h
  have hs : firstBranch e ∩ (M.fragment e 20 ∪ M.fragment e 21) ⊆
      M.fragment e 20 ∪ M.fragment e 21 := Finset.inter_subset_right
  have hb := Finset.card_le_card hs
  rw [Finset.card_union_of_disjoint (M.fragment_disjoint e),hL,hR] at hb
  omega

def labelFin (e : S.edgeSet) (t : Fin 22) (ht : t=20∨t=21) : Fin 6 :=
  ⟨(M.fragment e t).card,M.fragment_card_lt e t ht⟩

set_option maxHeartbeats 600000 in
@[simp] theorem labelFin_val (e : S.edgeSet) (t : Fin 22) (ht : t=20∨t=21) :
    (M.labelFin e t ht).val = (M.fragment e t).card := by
  unfold labelFin
  exact Fin.val_mk (M.fragment_card_lt e t ht)

set_option maxHeartbeats 600000 in
theorem extracted_pair (e : S.edgeSet) :
    AllowedPair (M.labelFin e 20 (.inl rfl)) (M.labelFin e 21 (.inr rfl)) := by
  refine mod_pair_cases _ _ ?_ ?_
  · simp only [labelFin_val]
    exact M.fragment_mod e
  · rintro ⟨h₁,h₂⟩
    apply M.not_both_unit_fragments e
    have h₁' := congrArg Fin.val h₁
    have h₂' := congrArg Fin.val h₂
    simp only [labelFin_val] at h₁' h₂'
    exact ⟨h₁',h₂'⟩

private theorem allowed_pair_symm : ∀ a b : Fin 6, AllowedPair a b → AllowedPair b a := by decide

theorem extracted_pair_symm (e : S.edgeSet) :
    AllowedPair (M.labelFin e 21 (.inr rfl)) (M.labelFin e 20 (.inl rfl)) :=
  allowed_pair_symm _ _ (M.extracted_pair e)

private theorem allowed_left_ne_one : ∀ a b : Fin 6, AllowedPair a b → a≠1 := by decide

theorem label_not_one (e : S.edgeSet) (t : Fin 22) (ht : t=20∨t=21) :
    M.labelFin e t ht≠1 := by
  rcases ht with rfl|rfl
  · exact allowed_left_ne_one _ _ (M.extracted_pair e)
  · exact allowed_left_ne_one _ _ (M.extracted_pair_symm e)

def rawLabel (z : RawID (S:=S)) : Fin 6 :=
  if ht : z.2=20∨z.2=21 then M.labelFin z.1 z.2 ht else 0

theorem rawLabel_on_port (z : RawID (S:=S)) (ht : z.2=20∨z.2=21) :
    M.rawLabel z=M.labelFin z.1 z.2 ht := by
  simp [rawLabel,ht]

theorem rawLabel_pair_of_distinct {z w : RawID (S:=S)}
    (hb : z.1=w.1) (hL : z.2=20∨z.2=21) (hR : w.2=20∨w.2=21)
    (hn : z.2≠w.2) : AllowedPair (M.rawLabel z) (M.rawLabel w) := by
  rcases z with ⟨e,i⟩
  rcases w with ⟨f,j⟩
  change e=f at hb
  subst f
  change i=20∨i=21 at hL
  change j=20∨j=21 at hR
  change i≠j at hn
  rcases hL with rfl|rfl <;> rcases hR with rfl|rfl
  · exact False.elim (hn rfl)
  · simpa [rawLabel] using M.extracted_pair e
  · simpa [rawLabel] using M.extracted_pair_symm e
  · exact False.elim (hn rfl)

end RawPartition
end
end ConnectedSix
