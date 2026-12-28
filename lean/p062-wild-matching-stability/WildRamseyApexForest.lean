import WildRamseyForestIndependent
import WildRamseyRecurrenceLimit

namespace WildRamseyApexForest
open Classical ForestPeel WildRamseyOrderedBlocks WildRamseySameColour
open WildRamseyThreshold WildRamseyApexNeighbour WildRamseyForestIndependent
open WildRamseyOriginalDensity WildRamseyTwoLayer WildRamseyRecurrenceLimit
open Filter Topology
noncomputable section
variable {Y : Type*} [Fintype Y] [DecidableEq Y]

/-- Ordinary Ramsey recurrence using a single vertex deletion to a forest.
    The deleted vertex need not be adjacent to every other target vertex:
    we embed non-induced. Palette size changes exactly from k+1 to k. -/
theorem apex_ramsey_step (H : SimpleGraph Y) (a : Y)
    (ha : (H.induce {y|y≠a}).IsAcyclic)
    (hm : 2≤Fintype.card {y : Y // y≠a})
    (k r : ℕ) (hk : 0<k) (hrpos : 0<r) (hr : RamseyAt H k r) :
    RamseyAt H (k+1) ((k+1)*(Fintype.card {y : Y // y≠a}-1)*(r-1)+2) := by
  classical
  let d := Fintype.card {y : Y // y≠a}-1
  let n := (k+1)*d*(r-1)+2
  change RamseyAt H (k+1) n
  intro c hc
  by_contra hn
  push_neg at hn
  let v : Fin n := ⟨0,by dsimp [n];omega⟩
  let U := (Finset.univ : Finset (Fin n)).erase v
  have hU : U.card=(k+1)*d*(r-1)+1 := by
    dsimp [U]
    rw [Finset.card_erase_of_mem (Finset.mem_univ v),Finset.card_univ,Fintype.card_fin]
    dsimp [n]
  have hBig : ∃ i : Fin (k+1),d*(r-1)<(U.filter (fun x=>c v x=i)).card := by
    by_contra h
    push_neg at h
    have hsum := Finset.card_le_mul_card_image_of_maps_to
      (s:=U) (t:=Finset.univ) (f:=c v) (fun _ _=>Finset.mem_univ _)
      (d*(r-1)) (fun i _=>h i)
    rw [hU,Finset.card_univ,Fintype.card_fin] at hsum
    have hbad : (k+1)*d*(r-1)+1≤(k+1)*d*(r-1) := by
      simpa [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using hsum
    omega
  obtain ⟨i,hI⟩ := hBig
  let G := colourGraph c hc i
  let S := U.filter (fun x=>c v x=i)
  let I := G.neighborSet v
  letI : Fintype I := Fintype.ofFinite _
  have hCard : Fintype.card I=S.card := by
    apply Fintype.card_of_subtype S
    intro x
    simp [S,U,I,G,colourGraph,SimpleGraph.mem_neighborSet,ne_comm]
  have hneigh : ¬Embeds (H.induce {y|y≠a}) (G.induce I) :=
    apex_neighbour_free H G a v (hn i)
  obtain ⟨T,_,hT,hInd⟩ := forest_free_independent (H.induce {y|y≠a})
    (G.induce I) ha hm hneigh Finset.univ
  have hsize : Fintype.card I≤d*T.card := by
    rw [←Finset.card_univ]
    exact hT
  have hR : r≤T.card := by
    by_contra h
    have hh : T.card≤r-1 := by omega
    have hmul := Nat.mul_le_mul_left d hh
    have hI' : d*(r-1)<Fintype.card I := by rw [hCard];exact hI
    omega
  obtain ⟨J,hJT,hJcard⟩ : ∃ J⊆T,J.card=r := Finset.exists_subset_card_eq hR
  have heq : Fintype.card (Fin r)=Fintype.card {x : I // x∈J} := by simp [hJcard]
  let e := Fintype.equivOfCardEq heq
  let f (x : Fin r) : Fin n := (e x).val.val
  have hfi : Function.Injective f := fun x y h=>e.injective (Subtype.ext (Subtype.ext h))
  have hav (x y : Fin r) (hne : x≠y) : c (f x) (f y)≠i := by
    intro he
    have hx := hJT (e x).property
    have hy := hJT (e y).property
    apply hInd (e x).val hx (e y).val hy
    exact ⟨fun h=>hne (hfi h),he⟩
  obtain ⟨j,hj⟩ := independent_drop_colour H k r hk hr c hc i f hfi hav
  exact hn j hj

/-- Original least-number ordinary recurrence in the positive palette
    indexing of WildRamseyOriginalDensity. -/
theorem apex_ordinary_recurrence (H : SimpleGraph Y) (a : Y)
    (ha : (H.induce {y|y≠a}).IsAcyclic)
    (hm : 2≤Fintype.card {y : Y // y≠a})
    (hn : Nonbipartite H) :
    ∀ n,R H (n+1)≤(n+2)*(Fintype.card {y : Y // y≠a}-1)*(R H n-1)+2 := by
  intro n
  have hr : 0<R H n := by have h:=R_ge_two H hn n;omega
  exact (R_least H (n+1)).2 (apex_ramsey_step H a ha hm (n+1) (R H n)
    (by omega) hr (R_least H n).1)

/-- Full all-index pointwise stability for every nonbipartite, native
    matching-immune graph with a one-vertex feedback set whose complement
    is a forest of at least two vertices. No universality of the apex. -/
theorem apex_forest_pointwise (H : SimpleGraph Y) (a : Y)
    (ha : (H.induce {y|y≠a}).IsAcyclic)
    (hm : 2≤Fintype.card {y : Y // y≠a})
    (hn : Nonbipartite H) (hi : MatchingImmune H) :
    Tendsto (fun n=>Real.log (W H (n+1):ℝ)/Real.log (R H (n+1):ℝ)) atTop (𝓝 1) :=
  recurrence_pointwise H hn hi (Fintype.card {y : Y // y≠a}-1)
    (by omega) (apex_ordinary_recurrence H a ha hm hn)

theorem apex_forest_defect_bound (H : SimpleGraph Y) (a : Y)
    (ha : (H.induce {y|y≠a}).IsAcyclic)
    (hm : 2≤Fintype.card {y : Y // y≠a})
    (hn : Nonbipartite H) (hi : MatchingImmune H) (n : ℕ) :
    0≤1-B H (n+1)/A H (n+1) ∧
      1-B H (n+1)/A H (n+1)≤
        (Real.log 2+Real.log ((Fintype.card {y : Y // y≠a}-1:ℕ):ℝ)+
          Real.log ((n+1:ℕ):ℝ))/(((n+1:ℕ):ℝ)*Real.log 2) :=
  recurrence_defect_bound H hn hi (Fintype.card {y : Y // y≠a}-1)
    (by omega) (apex_ordinary_recurrence H a ha hm hn) n

#print axioms apex_ramsey_step
#print axioms apex_ordinary_recurrence
#print axioms apex_forest_pointwise
#print axioms apex_forest_defect_bound
#check apex_forest_pointwise
end
end WildRamseyApexForest
