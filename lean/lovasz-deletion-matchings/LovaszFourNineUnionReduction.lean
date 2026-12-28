import LovaszFourNineUnionOrbits

namespace LovaszMin.FourNineUnionReduction
open FourNineCNF FourNineReduction FourNineUnionTable FourNinePairProfiles FourNineUnionSemantics
open FourNineUnionOrbits FourNineFirstThree FourNineUnique FourNineThreeUniqueChord BasisCatalog Classical
noncomputable section

/-- Exact original finite domain reduction. Four Option deletions are
handled by the previous verified original normal form, including
repeated or empty tests; every bad graph has a representation using
one of the actual root-fixing second-matching orbit representatives.
The other two selected matchings are complete native enumerator indices. -/
theorem original_bad9_to_union_rep (g : Graph 9) (ds : Test→Option W9)
    (ha : AdmissibleT g ds) (hm : MinimalT g ds) (hh : 5≤(High9 g).card) :
    ∃ (p : Fin 3) (b c d : Index) (G : Graph 9),
      b∈representatives p ∧ AdmissibleT G fixed9 ∧ MinimalT G fixed9 ∧ 5≤(High9 G).card ∧
      (∀ i,Matching G (fixed9 i) (mateAt i (selected (profileIndex p) b c d i))) ∧
      (∀ i : Test,i.val<3→∀ m,
        Matching G (fixed9 i) m→m=mateAt i (selected (profileIndex p) b c d i)) := by
  obtain ⟨p,B,haB,hmB,hhB,⟨ms,hM,hU⟩,h0⟩ := original_bad9_to_pair_profile g ds ha hm hh
  obtain ⟨k,hk⟩ := mateAt_complete (hM 1)
  let e := orbitPerm p k
  let G := encode e.symm (decode B)
  have hr (i : Test) : e (root9 i)=root9 i := orbit_root p k i
  have hroot (i : Test) : e.symm (root9 i)=root9 i := by apply e.injective; rw [e.apply_symm_apply,hr]
  obtain ⟨haG,hmG,hhG⟩ := relabel_fixed B e
      (fun i=>⟨i,hr i⟩) (fun i=>⟨i,hr i⟩) haB hmB hhB
  have hM0 : Matching G (fixed9 0) (mateAt 0 (profileIndex p)) := by
    have he := relabel_matching e h0
    have h' : labelMate e (mateAt 0 (profileIndex p))=mateAt 0 (profileIndex p) := orbit_primary p k
    simpa only [G,fixed9,hroot 0,h'] using he
  have hM1 : Matching G (fixed9 1) (mateAt 1 (rep p k)) := by
    have h' : Matching B (fixed9 1) (mateAt 1 k) := by rw [hk];exact hM 1
    have he := relabel_matching e h'
    have hd : labelMate e (mateAt 1 k)=mateAt 1 (rep p k) := orbit_second p k
    simpa only [G,fixed9,hroot 1,hd] using he
  obtain ⟨m2,hm2⟩ := haG 2
  obtain ⟨m3,hm3⟩ := haG 3
  obtain ⟨c,hc⟩ := mateAt_complete hm2
  obtain ⟨d,hd⟩ := mateAt_complete hm3
  let ks := selected (profileIndex p) (rep p k) c d
  have hMs : ∀ i,Matching G (fixed9 i) (mateAt i (ks i)) := by
    apply fin4Cases
    · simpa [ks,selected] using hM0
    · simpa [ks,selected] using hM1
    · simpa [ks,selected,hc] using hm2
    · simpa [ks,selected,hd] using hm3
  refine ⟨p,rep p k,c,d,G,rep_member p k,haG,hmG,hhG,hMs,?_⟩
  intro i hi m h
  have ht : ∀ n,Matching G (fixed9 i) n→n=labelMate e (ms i) := by
    simpa [fixed9,G,hroot i] using (relabel_unique_general e (hU i hi))
  exact (ht m h).trans (ht _ (hMs i)).symm

theorem original_bad9_excluded_if_union_certified
    (hCert : ∀ p : Fin 3,∀ b∈representatives p,∀ c d : Index,
      ∃ n r,FourNineUnionSemantics.check n (selected (profileIndex p) b c d) r=true)
    (g : Graph 9) (ds : Test→Option W9)
    (ha : AdmissibleT g ds) (hm : MinimalT g ds) :
    (High9 g).card≤4 := by
  by_contra h
  have hh : 5≤(High9 g).card := by omega
  obtain ⟨p,b,c,d,G,hb,haG,hmG,hhG,hM,hU⟩ := original_bad9_to_union_rep g ds ha hm hh
  obtain ⟨n,r,hr⟩ := hCert p b hb c d
  exact FourNineUnionSemantics.check_sound haG hmG hhG hM hU hr

#print axioms original_bad9_to_union_rep
#print axioms original_bad9_excluded_if_union_certified
end
end LovaszMin.FourNineUnionReduction
