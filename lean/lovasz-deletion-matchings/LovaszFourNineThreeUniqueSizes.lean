import LovaszFourNineThreeUniqueCount

/- Exact saturation of the forced-edge budget in the case of exactly two
   unique deletions. This establishes the disjoint pair of unique
   matchings and the 4,4,2,2 partition, but not yet its impossibility. -/
namespace LovaszMin.FourNineThreeUniqueSizes
open FourNineReduction FourNineCNF FourNineUnique FourNineThreeUniqueCount
open scoped BigOperators
open Classical
noncomputable section

def bound (g : Graph 9) (ms : Test→W9→W9) (i : Test) : Nat :=
  2+2*(if UniqueRoot g ms i then 1 else 0)

theorem local_bound {g : Graph 9} {ms : Test→W9→W9}
    (hm : ∀i,Matching g (fixed9 i) (ms i)) (i : Test) :
    (forceEdges g ms i).card ≤ bound g ms i := by
  have hcard : (forceEdges g ms i).card≤(ForcedLows g (root9 i) (ms i)).card :=
    Finset.card_image_le
  by_cases hi : UniqueRoot g ms i
  · simpa [bound,hi] using hcard.trans (forced_lows_le_four (hm i))
  · have hx : ∃ m,Matching g (fixed9 i) m ∧ m≠ms i := by
      by_contra! hn
      exact hi hn
    obtain ⟨m,hM,hneq⟩ := hx
    simpa [bound,hi] using hcard.trans (forced_lows_le_two (hm i) hM hneq.symm)

theorem exact_force_card {g : Graph 9} {ms : Test→W9→W9}
    (hm : ∀i,Matching g (fixed9 i) (ms i)) (hmin : MinimalT g fixed9)
    (hh : 5≤(High9 g).card) (h2 : (uniqueSet g ms).card=2) (i : Test) :
    (forceEdges g ms i).card = bound g ms i := by
  have hp := exact_two_unique_profile hm hmin hh h2
  have hcover := force_edges_native_exact hmin hm
  have hcount := incidence_exact (forceEdges g ms)
  rw [←hcover,hp.2.1] at hcount
  have hsum := sum_forced_le g ms hm
  rw [h2] at hsum
  have hsumF : (∑ k : Test,(forceEdges g ms k).card) = 12 := by omega
  have hsumB : (∑ k : Test,bound g ms k) = 12 := by
    unfold bound
    rw [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_boole]
    change (∑ _k : Test,2)+2*(uniqueSet g ms).card=12
    rw [h2]
    decide
  by_contra hn
  have hlt := lt_of_le_of_ne (local_bound hm i) hn
  have hltSum : (∑ k : Test,(forceEdges g ms k).card) <
      (∑ k : Test,bound g ms k) :=
    Finset.sum_lt_sum (fun k _=>local_bound hm k) ⟨i,Finset.mem_univ _,hlt⟩
  omega

def selectedEdges (m : W9→W9) : Finset (Sym2 W9) :=
  (Lows m).image (fun a => s(a,m a))

theorem force_subset_selected (g : Graph 9) (ms : Test→W9→W9) (i : Test) :
    forceEdges g ms i ⊆ selectedEdges (ms i) := by
  apply Finset.image_subset_image
  intro u hu
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hu).2.1⟩

theorem unique_selected_eq_force {g : Graph 9} {ms : Test→W9→W9}
    (hm : ∀i,Matching g (fixed9 i) (ms i)) (hmin : MinimalT g fixed9)
    (hh : 5≤(High9 g).card) (h2 : (uniqueSet g ms).card=2)
    {i : Test} (hi : UniqueRoot g ms i) :
    forceEdges g ms i = selectedEdges (ms i) := by
  apply Finset.eq_of_subset_of_card_le (force_subset_selected g ms i)
  have hcount : (selectedEdges (ms i)).card ≤ 4 := by
    calc
      _ ≤ (Lows (ms i)).card := Finset.card_image_le
      _ = 4 := matching_lows_four (hm i)
  rw [exact_force_card hm hmin hh h2 i,bound,if_pos hi]
  exact hcount

theorem selected_mem_of_retained {g : Graph 9} {r : W9} {m : W9→W9}
    (hm : Matching g (some r) m) {v : W9} (hv : v≠r) :
    s(v,m v) ∈ selectedEdges m := by
  have hn := matching_noFixed hm (fun h=>hv (Option.some.inj h).symm)
  rcases lt_or_gt_of_ne hn.symm with hl|hl
  · exact Finset.mem_image.mpr ⟨v,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hl⟩,rfl⟩
  · have hi := BasisCatalog.mate_involution hm v
    have he : s(m v,m (m v)) = s(v,m v) := by rw [hi,Sym2.eq_swap]
    have hlo : m v<m (m v) := by rwa [hi]
    exact Finset.mem_image.mpr ⟨m v,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hlo⟩,he⟩

theorem unique_pair_disjoint {g : Graph 9} {ms : Test→W9→W9}
    (hm : ∀i,Matching g (fixed9 i) (ms i)) (hmin : MinimalT g fixed9)
    (hh : 5≤(High9 g).card) (h2 : (uniqueSet g ms).card=2)
    {i j : Test} (hij : i≠j) (hi : UniqueRoot g ms i) (hj : UniqueRoot g ms j) :
    Disjoint (selectedEdges (ms i)) (selectedEdges (ms j)) := by
  rw [←unique_selected_eq_force hm hmin hh h2 hi,←unique_selected_eq_force hm hmin hh h2 hj]
  exact (exact_two_unique_profile hm hmin hh h2).2.2.2 i j hij

#print axioms exact_force_card
#print axioms unique_selected_eq_force
#print axioms selected_mem_of_retained
#print axioms unique_pair_disjoint
end
end LovaszMin.FourNineThreeUniqueSizes
