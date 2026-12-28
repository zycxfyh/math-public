import LovaszFourNineNoLowCluster

/- UNCOMPILED next structural increment. A retained, unmarked
2-valent vertex u has exactly two neighbors a,b. If these are
adjacent, that edge cannot be used in any tested matching. If some
third x is adjacent to both a,b, any tested matching with a-x must
contain u-b, so the existing certified four-switch replaces a-x by
u-a and x-b. Both cases contradict actual edge-minimality.
This establishes the local no-loop / no-parallel-edge obligations
for a possible future 3-to-1 contraction, without asserting that
contraction, running a solver or introducing a new graph model. -/
namespace LovaszMin.FourNineSingleMid
open FourNineReduction FourNineCNF FourNineUnique
open FourNineLocalReduction FourNineNoLowCluster BasisCatalog Classical
noncomputable section

theorem unmarked_mid_no_triangle {g : Graph 9}
    (ha : AdmissibleT g fixed9) (hm : MinimalT g fixed9)
    {u a b : W9} (hu : Unmarked u) (hmid : Mid g u a b) :
    g.adj a b ≠ true := by
  intro eab
  obtain ⟨i,hi⟩ := hm a b eab
  obtain ⟨m,hM⟩ := ha i
  have hab := forced_orientation hi hM
  have hba := mate_symm hM hmid.1 hab
  have hret : fixed9 i ≠ some u := fun h=>hu i (Option.some.inj h).symm
  have eu := (hM.2 u hret).2.2
  have hua : u≠a := adj_ne ((hmid.2 a).mpr (Or.inl rfl))
  have hub : u≠b := adj_ne ((hmid.2 b).mpr (Or.inr rfl))
  rcases (hmid.2 _).mp eu with hma|hmb
  · have h := mate_symm hM hua hma
    exact hub (h.symm.trans hab)
  · have h := mate_symm hM hub hmb
    exact hua (h.symm.trans hba)

theorem unmarked_mid_no_common_neighbor {g : Graph 9}
    (ha : AdmissibleT g fixed9) (hm : MinimalT g fixed9)
    {u a b x : W9} (hu : Unmarked u) (hmid : Mid g u a b)
    (hxu : x≠u) (exa : g.adj a x=true) : g.adj b x≠true := by
  intro exb
  obtain ⟨i,hi⟩ := hm a x exa
  obtain ⟨m,hM⟩ := ha i
  have hax := forced_orientation hi hM
  have hua : u≠a := adj_ne ((hmid.2 a).mpr (Or.inl rfl))
  have hub : u≠b := adj_ne ((hmid.2 b).mpr (Or.inr rfl))
  have hret : fixed9 i ≠ some u := fun h=>hu i (Option.some.inj h).symm
  have hum : m u=b := by
    rcases (hmid.2 _).mp (hM.2 u hret).2.2 with hma|hmb
    · have ham := mate_symm hM hua hma
      exact False.elim (hxu (hax.symm.trans ham))
    · exact hmb
  obtain ⟨p,hp,hnew⟩ := four_switch hM (adj_ne exa) hua.symm hmid.1
    hxu (adj_ne exb).symm hub hax hum
    (adj_symm ((hmid.2 a).mpr (Or.inl rfl))) (adj_symm exb)
  exact hxu ((forced_orientation hi hp).symm.trans hnew)

theorem unmarked_mid_no_twin {g : Graph 9}
    (ha : AdmissibleT g fixed9) (hm : MinimalT g fixed9)
    {u v a b : W9} (hu : Unmarked u) (huv : u≠v)
    (hmid : Mid g u a b) : ¬ Mid g v a b := by
  intro hv
  have eav := adj_symm ((hv.2 a).mpr (Or.inl rfl))
  have ebv := adj_symm ((hv.2 b).mpr (Or.inr rfl))
  exact unmarked_mid_no_common_neighbor ha hm hu hmid huv.symm eav ebv

/-- In the original bad fixed-root graph, any two DISTINCT adjacent
neighbors of a low unmarked vertex are its entire neighbor set.
This transfers from the concrete graph degree predicate and the
already verified no-unmarked-leaf theorem. -/
theorem low_unmarked_two_neighbors {g : Graph 9}
    (ha : AdmissibleT g fixed9) (hm : MinimalT g fixed9)
    (hh : 5≤(High9 g).card) {u a b : W9}
    (hu : Unmarked u) (hlow : degree g u<3) (hab : a≠b)
    (eua : g.adj u a=true) (eub : g.adj u b=true) : Mid g u a b := by
  let ms := fun i=>Classical.choose (ha i)
  have hs : ∀i,Matching g (fixed9 i) (ms i) := fun i=>Classical.choose_spec (ha i)
  have hdu : degree g u=2 := by
    have hdpos := degree_pos_fixed9 hs u
    have hnd := no_unmarked_leaf9 ha hm hh hu
    omega
  obtain ⟨c,hc⟩ := mid_from_degree_two hdu eub
  have hac : a=c := by
    rcases (hc.2 _).mp eua with h|h
    · exact h
    · exact False.elim (hab h)
  simpa [←hac] using hc

theorem low_unmarked_no_triangle {g : Graph 9}
    (ha : AdmissibleT g fixed9) (hm : MinimalT g fixed9)
    (hh : 5≤(High9 g).card) {u a b : W9}
    (hu : Unmarked u) (hlow : degree g u<3) (hab : a≠b)
    (eua : g.adj u a=true) (eub : g.adj u b=true) : g.adj a b≠true :=
  unmarked_mid_no_triangle ha hm hu
    (low_unmarked_two_neighbors ha hm hh hu hlow hab eua eub)

theorem low_unmarked_no_four_cycle {g : Graph 9}
    (ha : AdmissibleT g fixed9) (hm : MinimalT g fixed9)
    (hh : 5≤(High9 g).card) {u a b x : W9}
    (hu : Unmarked u) (hlow : degree g u<3) (hab : a≠b)
    (hxu : x≠u) (eua : g.adj u a=true) (eub : g.adj u b=true)
    (eax : g.adj a x=true) : g.adj b x≠true :=
  unmarked_mid_no_common_neighbor ha hm hu
    (low_unmarked_two_neighbors ha hm hh hu hlow hab eua eub) hxu eax

#print axioms unmarked_mid_no_triangle
#print axioms unmarked_mid_no_common_neighbor
#print axioms unmarked_mid_no_twin
#print axioms low_unmarked_no_triangle
#print axioms low_unmarked_no_four_cycle
end
end LovaszMin.FourNineSingleMid
