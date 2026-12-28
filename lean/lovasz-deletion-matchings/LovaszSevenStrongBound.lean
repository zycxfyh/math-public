import LovaszSevenResidualCert

namespace LovaszMin.FourGenericLabeling
open Classical BasisCatalog FourSmallGeneral
noncomputable section

def fixedRoot {n : Nat} (hn : 4≤n) (i : Fin 4) : Fin n := Fin.castLE hn i
theorem fixedRoot_injective {n : Nat} (hn : 4≤n) :
    Function.Injective (fixedRoot hn) := by
  intro i j he
  exact Fin.ext (congrArg (fun x : Fin n=>x.val) he)

def fixedMarks {n : Nat} (hn : 4≤n) (i : Fin 4) : Option (Fin n) := some (fixedRoot hn i)

theorem permutation_for_roots {n : Nat} (hn : 4≤n) (q : Fin 4→Fin n)
    (hq : Function.Injective q) :
    ∃ e : Equiv.Perm (Fin n), ∀ i,e (fixedRoot hn i)=q i := by
  have build (k : Nat) (hk : k≤4) :
      ∃ e : Equiv.Perm (Fin n), ∀ i : Fin 4,i.val<k→e (fixedRoot hn i)=q i := by
    induction k with
    | zero => exact ⟨Equiv.refl _,fun i h=>False.elim (Nat.not_lt_zero _ h)⟩
    | succ k ih =>
      obtain ⟨e,he⟩ := ih (by omega)
      let j : Fin 4 := ⟨k,by omega⟩
      let e' := e.trans (Equiv.swap (e (fixedRoot hn j)) (q j))
      refine ⟨e',?_⟩
      intro i hi
      by_cases hij : i=j
      · subst i
        simp [e']
      · have hprev : i.val<k := by
          have hnval : i.val≠k := fun hh=>hij (Fin.ext hh)
          omega
        have hp := he i hprev
        have h1 : e (fixedRoot hn i)≠e (fixedRoot hn j) :=
          fun hh=>hij (fixedRoot_injective hn (e.injective hh))
        have h2 : e (fixedRoot hn i)≠q j := fun hh=>hij (hq (hp.symm.trans hh))
        change Equiv.swap (e (fixedRoot hn j)) (q j) (e (fixedRoot hn i))=q i
        rw [Equiv.swap_apply_of_ne_of_ne h1 h2,hp]
  obtain ⟨e,he⟩ := build 4 (by decide)
  exact ⟨e,fun i=>he i i.isLt⟩

theorem relabel_degree {n : Nat} (e : Fin n≃Fin n) (g : Graph n) (v : Fin n) :
    degree (encode e.symm (decode g)) v=degree g (e v) := by
  have h := degree_transport e.symm (decode g) (e v)
  have h' := degree_transport (Equiv.refl (Fin n)) (decode g) (e v)
  simp only [e.symm_apply_apply] at h
  simpa [encode_decode] using h.trans (by simpa [encode_decode] using h'.symm)

theorem normalize_fixed {n : Nat} (hn : 4≤n) (g : Graph n) (q : Fin 4→Fin n)
    (hq : Function.Injective q)
    (ha : AdmissibleT g (some∘q)) (hm : MinimalT g (some∘q)) :
    ∃ e : Fin n≃Fin n, (∀ i,e (fixedRoot hn i)=q i) ∧
      AdmissibleT (encode e.symm (decode g)) (fixedMarks hn) ∧
      MinimalT (encode e.symm (decode g)) (fixedMarks hn) := by
  obtain ⟨e,he⟩ := permutation_for_roots hn q hq
  let G := encode e.symm (decode g)
  have hroot (i : Fin 4) : e.symm (q i)=fixedRoot hn i := by rw [←he i,e.symm_apply_apply]
  have ha' : AdmissibleT G (fixedMarks hn) := by
    intro i
    obtain ⟨m,hm'⟩ := ha i
    refine ⟨labelMate e m,?_⟩
    simpa [G,fixedMarks,hroot i] using relabel_matching e hm'
  have hm' : MinimalT G (fixedMarks hn) := by
    intro a b hadj
    obtain ⟨i,hi⟩ := hm (e a) (e b) ((encode_relabel_adj e g _ _).mp hadj)
    refine ⟨i,?_⟩
    intro hp
    let H := nativeRemove (decode g) (e a) (e b)
    let Z : Finset (Fin n) := {q i}
    have hN : NativePerfect H Z := by
      apply (pairing_transport e.symm H Z (some (e.symm (q i)))
        (by intro v; simp [Z,eq_comm])).mpr
      simpa [H,encode_remove,G,fixedMarks,hroot i] using hp
    have h0 := (pairing_transport (Equiv.refl (Fin n)) H Z (some (q i))
      (by intro v; simp [Z,eq_comm])).mp hN
    exact hi (by simpa [H,encode_remove,encode_decode] using h0)
  exact ⟨e,he,ha',hm'⟩

#print axioms normalize_fixed
end
end LovaszMin.FourGenericLabeling

namespace LovaszMin.SevenResidual
open Classical FourSmallGeneral FourGenericHierarchy FourGenericLabeling
noncomputable section

theorem seven_high_at_most_two (g : Graph 7) (ds : Fin 4→Option (Fin 7))
    (ha : AdmissibleT g ds) (hm : MinimalT g ds) : (High g).card≤2 := by
  by_contra hn
  have hh : 3≤(High g).card := by omega
  obtain ⟨q,hds,hq,hhigh,hmin⟩ := seven_bad_residual g ds ha hm hh
  rw [hds] at ha hm
  obtain ⟨e,he,ha',hm'⟩ := normalize_fixed (by decide : 4≤7) g q hq ha hm
  let G := encode e.symm (decode g)
  have haG : AdmissibleT G marks := ha'
  have hmG : MinimalT G marks := hm'
  have hOther (j : Fin 3) : 3≤degree G (other j) := by
    rw [relabel_degree e g (other j)]
    apply hhigh
    intro i h
    have h' : other j = root i := e.injective (h.trans (he i).symm)
    have hv := congrArg Fin.val h'
    change j.val+4=i.val at hv
    omega
  have hLo (v : Fin 7) : 2≤degree G v := by
    rw [relabel_degree e g v]
    exact hmin (e v)
  have hBound : (High G).card≤3 :=
    FourSevenStrong.seven_exclusion_strong_labeled G marks haG hmG
  let S : Finset (Fin 7) := (Finset.univ : Finset (Fin 3)).image other
  have hS : S.card=3 := by decide +kernel
  have hr (i : Fin 4) : degree G (root i)=2 := by
    have hlo := hLo (root i)
    by_contra hd
    have hhi : 3≤degree G (root i) := by omega
    have hnot : root i∉S := by
      intro hmem
      obtain ⟨j,_,heq⟩ := Finset.mem_image.mp hmem
      have hv := congrArg Fin.val heq
      change j.val+4=i.val at hv
      omega
    have hs : insert (root i) S ⊆ High G := by
      intro v hv
      rcases Finset.mem_insert.mp hv with h|h
      · subst v
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hhi⟩
      · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp h
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hOther j⟩
    have hb := Finset.card_le_card hs
    rw [Finset.card_insert_of_notMem hnot,hS] at hb
    omega
  have hdeg (j : Fin 3) : 3≤degree G (other j) ∧ degree G (other j)≤4 :=
    ⟨hOther j,neighbors_le_tests haG hmG (other j)⟩
  exact no_fixed_high_residual G haG hmG hr hdeg

theorem nine_high_at_most_three (g : Graph 9) (ds : Fin 4→Option (Fin 9))
    (ha : AdmissibleT g ds) (hm : MinimalT g ds) : (High g).card≤3 :=
  strong_nine_of_seven seven_high_at_most_two g ds ha hm

theorem eleven_bad_has_high_structure (g : Graph 11) (ds : Fin 4→Option (Fin 11))
    (ha : AdmissibleT g ds) (hm : MinimalT g ds) (hh : 5≤(High g).card) :
    ∃ q : Fin 4→Fin 11, ds=FourGenericContractionGeometry.marksQ q ∧ Function.Injective q ∧
      (∀ v,(∀ i,v≠q i)→3≤degree g v) ∧ ∀ v,2≤degree g v :=
  eleven_bad_residual nine_high_at_most_three g ds ha hm hh

#print axioms seven_high_at_most_two
#print axioms nine_high_at_most_three
#print axioms eleven_bad_has_high_structure
end
end LovaszMin.SevenResidual

