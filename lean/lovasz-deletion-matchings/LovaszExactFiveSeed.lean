import LovaszExactFiveDescent
import LovaszDenseOriginal
namespace LovaszMin.ExactFiveGrowth
open Classical BasisCatalog FourSmallGeneral FourGenericPrune FourGenericContractionGeometry
  FourGenericContractionDegree FourGenericContractionMatching FourGenericLowReduction FourGenericHierarchy
  FourGenericRootReduction
noncomputable section

theorem sharp13_seed (g : Graph 13) (q : Fin 4→Fin 13)
    (ha : AdmissibleT g (marksQ q)) (hm : MinimalT g (marksQ q)) (hh : (High g).card=5) :
    ∃ g11 : Graph 11, ∃ q11 : Fin 4→Fin 11,
      (AdmissibleT g11 (marksQ q11) ∧ MinimalT g11 (marksQ q11) ∧ (High g11).card=4) ∧
    ∃ g9 : Graph 9, ∃ q9 : Fin 4→Fin 9,
      (AdmissibleT g9 (marksQ q9) ∧ MinimalT g9 (marksQ q9) ∧ (High g9).card=3) ∧
    ∃ g7 : Graph 7, ∃ q7 : Fin 4→Fin 7,
      (AdmissibleT g7 (marksQ q7) ∧ MinimalT g7 (marksQ q7) ∧ (High g7).card=2) ∧
    ∃ g5 : Graph 5, ∃ q5 : Fin 4→Fin 5,
      AdmissibleT g5 (marksQ q5) ∧ MinimalT g5 (marksQ q5) ∧ (High g5).card=1 ∧
      (Resource g5 q5).card=(Resource g q).card+4 := by
  obtain ⟨u,a,b,P,e,ha11,hm11,h11,r11⟩ := sharp_descent
    ElevenFinal.eleven_high_at_most_four ha hm hh (by decide)
  let g11 := encode e (fusedGraph g P.au P.ab)
  let q11 := e∘projectedRoot P
  obtain ⟨u,a,b,P,e,ha9,hm9,h9,r9⟩ := sharp_descent
    SevenResidual.nine_high_at_most_three ha11 hm11 h11 (by decide)
  let g9 := encode e (fusedGraph g11 P.au P.ab)
  let q9 := e∘projectedRoot P
  obtain ⟨u,a,b,P,e,ha7,hm7,h7,r7⟩ := sharp_descent
    SevenResidual.seven_high_at_most_two ha9 hm9 h9 (by decide)
  let g7 := encode e (fusedGraph g9 P.au P.ab)
  let q7 := e∘projectedRoot P
  obtain ⟨u,a,b,P,e,ha5,hm5,h5,r5⟩ := sharp_descent
    FiveAllRootBound.five_any_tests_high_at_most_one ha7 hm7 h7 (by decide)
  let g5 := encode e (fusedGraph g7 P.au P.ab)
  let q5 := e∘projectedRoot P
  have hr : (Resource g5 q5).card = (Resource g q).card+4 := by
    change (Resource g11 q11).card=(Resource g q).card+1 at r11
    change (Resource g9 q9).card=(Resource g11 q11).card+1 at r9
    change (Resource g7 q7).card=(Resource g9 q9).card+1 at r7
    change (Resource g5 q5).card=(Resource g7 q7).card+1 at r5
    omega
  exact ⟨g11,q11,⟨ha11,hm11,h11⟩,g9,q9,⟨ha9,hm9,h9⟩,g7,q7,⟨ha7,hm7,h7⟩,
    g5,q5,ha5,hm5,h5,hr⟩

theorem degree_sum_even5 (g : Graph 5) :
    ∃ k : Nat, ∑ v : Fin 5, degree g v = 2*k := by
  refine ⟨(decode g).edgeFinset.card,?_⟩
  simp only [degree_decode_generic]
  exact (decode g).sum_degrees_eq_twice_card_edges

/-- A rich sharp seed necessarily has a unique degree-four center
and each of its four other vertices has degree two. -/
theorem rich_seed_degrees (g : Graph 5) (q : Fin 4→Fin 5)
    (ha : AdmissibleT g (marksQ q)) (hm : MinimalT g (marksQ q))
    (hh : (High g).card=1) (hr : 4≤(Resource g q).card) :
    ∃ v : Fin 5, degree g v=4 ∧ ∀ w, w≠v → degree g w=2 := by
  obtain ⟨v,hv⟩ := Finset.card_eq_one.mp hh
  have vhigh : 3≤degree g v := by
    have h : v∈High g := by simp [hv]
    exact (Finset.mem_filter.mp h).2
  have low (w : Fin 5) (hne : w≠v) : degree g w<3 := by
    by_contra! h
    have hmem : w∈High g := Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
    simpa [hv,hne] using hmem
  have cap := degree_cap ha hm v
  have hd4 : degree g v=4 := by
    by_contra hn
    have hd3 : degree g v=3 := by omega
    have sub : Resource g q ⊆ Finset.univ.erase v := by
      intro w hw
      refine Finset.mem_erase.mpr ⟨?_,Finset.mem_univ _⟩
      intro h
      subst w
      simp [Resource,hd3] at hw
    have card : (Finset.univ.erase v : Finset (Fin 5)).card=4 := by simp
    have eq := Finset.eq_of_subset_of_card_le sub (by omega)
    have d2 (w : Fin 5) (hw : w≠v) : degree g w=2 := by
      have hm : w∈Resource g q := by rw [eq];simp [hw]
      rcases (Finset.mem_filter.mp hm).2 with h|⟨h,_⟩
      · have := low w hw;omega
      · exact h
    obtain ⟨k,hk⟩ := degree_sum_even5 g
    have hs : (∑ w : Fin 5,degree g w)=11 := by
      rw [←Finset.sum_erase_add _ _ (Finset.mem_univ v)]
      have hsum : (∑ w ∈ Finset.univ.erase v,degree g w) = ∑ _w ∈ Finset.univ.erase v, (2:Nat) :=
        Finset.sum_congr rfl (fun w hw => d2 w (Finset.mem_erase.mp hw).1)
      rw [hsum,Finset.sum_const,card,hd3]
      decide
    omega
  have all_adj (w : Fin 5) (hw : w≠v) : g.adj v w=true := by
    let S := Finset.univ.filter (fun x=>g.adj v x=true)
    have hs : S⊆Finset.univ.erase v := by
      intro x hx
      exact Finset.mem_erase.mpr ⟨(adj_ne (Finset.mem_filter.mp hx).2).symm,Finset.mem_univ _⟩
    have hc : S.card=4 := by rw [←FourSmall.degree_eq_filter_card];exact hd4
    have eq := Finset.eq_of_subset_of_card_le hs (by simp [hc])
    have hwS : w∈S := by rw [eq];simp [hw]
    exact (Finset.mem_filter.mp hwS).2
  refine ⟨v,hd4,?_⟩
  intro x hx
  have px := degree_pos_edge (adj_symm (all_adj x hx))
  have lx := low x hx
  by_contra h2
  have dx : degree g x=1 := by omega
  have sub : Resource g q ⊆ Finset.univ.erase x := by
    intro w hw
    refine Finset.mem_erase.mpr ⟨?_,Finset.mem_univ _⟩
    intro h
    subst w
    simp [Resource,dx] at hw
  have card : (Finset.univ.erase x : Finset (Fin 5)).card=4 := by simp
  have eq := Finset.eq_of_subset_of_card_le sub (by omega)
  have d2 (w : Fin 5) (h1 : w≠v) (h2 : w≠x) : degree g w=2 := by
    have hm : w∈Resource g q := by rw [eq];simp [h2]
    rcases (Finset.mem_filter.mp hm).2 with h|⟨h,_⟩
    · have := low w h1;omega
    · exact h
  obtain ⟨k,hk⟩ := degree_sum_even5 g
  have hvx : v∈Finset.univ.erase x := by simp [hx.symm]
  have card' : ((Finset.univ.erase x).erase v : Finset (Fin 5)).card=3 := by simp [Finset.card_erase_of_mem hvx,card]
  have hs : (∑ w : Fin 5,degree g w)=11 := by
    rw [←Finset.sum_erase_add _ _ (Finset.mem_univ x),←Finset.sum_erase_add _ _ hvx]
    have hsum : (∑ w ∈ (Finset.univ.erase x).erase v,degree g w) =
        ∑ _w ∈ (Finset.univ.erase x).erase v, (2:Nat) :=
      Finset.sum_congr rfl (fun w hw => d2 w (Finset.mem_erase.mp hw).1
        (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1)
    rw [hsum,Finset.sum_const,card',hd4,dx]
    decide
  omega

#print axioms sharp13_seed
#print axioms rich_seed_degrees
end
end LovaszMin.ExactFiveGrowth
