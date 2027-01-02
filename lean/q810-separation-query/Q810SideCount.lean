import Q810ChoiceQuery
import Q810CrossClassify

namespace Q810
open SimpleGraph
variable {V : Type*} [LinearOrder V] [Fintype V]

noncomputable def nonneighborRest (G : SimpleGraph V) (A : Finset V) (u : V) : Finset V := by
  classical
  exact A.filter (fun w => w ≠ u ∧ ¬ G.Adj u w)

@[simp] theorem mem_nonneighborRest (G : SimpleGraph V) (A : Finset V) (u w : V) :
    w ∈ nonneighborRest G A u ↔ w ∈ A ∧ w ≠ u ∧ ¬ G.Adj u w := by
  classical
  simp [nonneighborRest]

theorem nonneighbor_not_self (G : SimpleGraph V) (A : Finset V) (u : V) :
    u ∉ nonneighborRest G A u :=
  fun h => ((mem_nonneighborRest G A u u).mp h).2.1 rfl

theorem nonneighbor_not_outside (G : SimpleGraph V) (A : Finset V) (u v : V)
    (h : v ∉ A) : v ∉ nonneighborRest G A u :=
  fun hm => h ((mem_nonneighborRest G A u v).mp hm).1

noncomputable def sideClass (G : SimpleGraph V) (A : Finset V) (u v : V) :
    Finset (Query V) := by
  classical
  exact Finset.univ.filter (SideMiss G A u v)

@[simp] theorem mem_sideClass (G : SimpleGraph V) (A : Finset V) (u v : V) (q : Query V) :
    q ∈ sideClass G A u v ↔ SideMiss G A u v q := by
  classical
  simp [sideClass]

noncomputable def sideLift (G : SimpleGraph V) (A : Finset V) (u v : V)
    (huv : u ≠ v) (p : ↥(choiceSet (nonneighborRest G A u) v)) : Query V :=
  chosenQuery (nonneighborRest G A u) u v (nonneighbor_not_self G A u) huv p

theorem sideLift_mem (G : SimpleGraph V) (A : Finset V) (u v : V)
    (huv : u ≠ v) (p : ↥(choiceSet (nonneighborRest G A u) v)) :
    SideMiss G A u v (sideLift G A u v huv p) := by
  have ht : (sideLift G A u v huv p).kept = insert u (insert v p.val.1) :=
    chosenQuery_kept _ _ _ _ _ _
  have hpair := chosenQuery_pair (nonneighborRest G A u) u v
    (nonneighbor_not_self G A u) huv p
  have hp := (mem_choiceSet (nonneighborRest G A u) v p.val).mp p.property
  refine ⟨?_,?_,?_,?_⟩
  · rw [ht]
    exact Finset.mem_insert_self _ _
  · rw [ht]
    exact Finset.mem_insert.mpr (Or.inr (Finset.mem_insert_self _ _))
  · exact hpair.elim (fun h => Or.inl h.1) (fun h => Or.inr h.2)
  · intro w hw hwu hwv
    rw [ht] at hw
    have hR : w ∈ p.val.1 := by
      rcases Finset.mem_insert.mp hw with e | h
      · exact False.elim (hwu e)
      rcases Finset.mem_insert.mp h with e | h
      · exact False.elim (hwv e)
      · exact h
    have hm := (mem_nonneighborRest G A u w).mp (hp.1 hR)
    exact ⟨hm.1,hm.2.2⟩

theorem sideLift_surj (G : SimpleGraph V) (A : Finset V) (u v : V)
    (huv : u ≠ v) (q : Query V) (hq : SideMiss G A u v q) :
    ∃ p : ↥(choiceSet (nonneighborRest G A u) v), sideLift G A u v huv p = q := by
  let R := (q.kept.erase u).erase v
  let w := otherEnd u q
  have hp := otherEnd_spec u q hq.2.2.1
  have hRN : R ⊆ nonneighborRest G A u := by
    intro x hx
    obtain ⟨hxv,hx'⟩ := Finset.mem_erase.mp hx
    obtain ⟨hxu,hxt⟩ := Finset.mem_erase.mp hx'
    obtain ⟨hA,hAdj⟩ := hq.2.2.2 x hxt hxu hxv
    exact (mem_nonneighborRest G A u x).mpr ⟨hA,hxu,hAdj⟩
  have hw : w ∈ insert v R := by
    by_cases he : w = v
    · exact Finset.mem_insert.mpr (Or.inl he)
    · exact Finset.mem_insert.mpr (Or.inr
        (Finset.mem_erase.mpr ⟨he,Finset.mem_erase.mpr ⟨hp.2.1.symm,hp.2.2⟩⟩))
  let p : ↥(choiceSet (nonneighborRest G A u) v) :=
    ⟨(R,w),(mem_choiceSet _ _ _).mpr ⟨hRN,hw⟩⟩
  have hve : v ∈ q.kept.erase u := Finset.mem_erase.mpr ⟨huv.symm,hq.2.1⟩
  have ht : insert u (insert v R) = q.kept := by
    change insert u (insert v ((q.kept.erase u).erase v)) = q.kept
    rw [Finset.insert_erase hve,Finset.insert_erase hq.1]
  refine ⟨p,query_eq_of_pair (u := u) (w := w) ?_ hp.1 ?_⟩
  · exact chosenQuery_pair (nonneighborRest G A u) u v (nonneighbor_not_self G A u) huv p
  · exact (chosenQuery_kept (nonneighborRest G A u) u v (nonneighbor_not_self G A u) huv p).trans ht

theorem sideClass_image (G : SimpleGraph V) (A : Finset V) (u v : V) (huv : u ≠ v) :
    ((choiceSet (nonneighborRest G A u) v).attach.image (sideLift G A u v huv)) =
      sideClass G A u v := by
  classical
  ext q
  constructor
  · intro hq
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hq
    exact (mem_sideClass _ _ _ _ _).mpr (sideLift_mem G A u v huv p)
  · intro hq
    obtain ⟨p,he⟩ := sideLift_surj G A u v huv q ((mem_sideClass _ _ _ _ _).mp hq)
    exact Finset.mem_image.mpr ⟨p,Finset.mem_attach _ _,he⟩

theorem sideClass_card (G : SimpleGraph V) (A : Finset V) (u v : V)
    (huv : u ≠ v) (hv : v ∉ A) :
    (sideClass G A u v).card = choiceCount (nonneighborRest G A u).card := by
  classical
  calc
    _ = ((choiceSet (nonneighborRest G A u) v).attach.image (sideLift G A u v huv)).card :=
      congrArg Finset.card (sideClass_image G A u v huv).symm
    _ = (choiceSet (nonneighborRest G A u) v).attach.card :=
      Finset.card_image_of_injective _ (chosenQuery_injective (nonneighborRest G A u) u v
        (nonneighbor_not_self G A u) (nonneighbor_not_outside G A u v hv) huv)
    _ = (choiceSet (nonneighborRest G A u) v).card := Finset.card_attach
    _ = _ := choiceSet_card _ _ (nonneighbor_not_outside G A u v hv)

end Q810
