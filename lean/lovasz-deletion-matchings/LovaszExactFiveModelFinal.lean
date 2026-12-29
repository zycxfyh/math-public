import LovaszExactFiveSplitLift
namespace LovaszMin.ExactFiveGrowth
open Classical BasisCatalog FourSmallGeneral FourGenericPrune FourGenericContractionGeometry
  FourGenericContractionDegree FourGenericContractionMatching FourGenericLowReduction
noncomputable section

theorem rich_seed_model (g:Graph 5) (q:Fin 4→Fin 5)
    (ha:AdmissibleT g (marksQ q)) (hm:MinimalT g (marksQ q))
    (hh:(High g).card=1) (hr:4≤(Resource g q).card) :
    ∃ C:Config, Nonempty (Realization g q C) := by
  obtain ⟨B⟩ := rich_seed_bowtie g q ha hm hh hr
  obtain ⟨v,hv,hd⟩ := rich_seed_degrees g q ha hm hh hr
  have hsub : Finset.univ.erase B.center ⊆ Finset.univ.filter (fun w=>g.adj B.center w=true) := by
    intro w hw
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,B.center_edges w (Finset.mem_erase.mp hw).1⟩
  have hcard := Finset.card_le_card hsub
  rw [←FourSmall.degree_eq_filter_card] at hcard
  simp at hcard
  have hcv : B.center=v := by
    by_contra h
    have H:=hd B.center h
    omega
  obtain ⟨C,_,_,R⟩ := seed_realization B (hcv ▸ hv) (fun w hw=>hd w (by rwa [←hcv]))
  exact ⟨C,R⟩

theorem sharp_model_step {n k r : Nat}
    (hb : ∀ (g : Graph (n-2)) (ds : Fin 4→Option (Fin (n-2))),
      AdmissibleT g ds → MinimalT g ds → (High g).card≤k)
    (prev : ∀ (g : Graph (n-2)) (q:Fin 4→Fin (n-2)),
      AdmissibleT g (marksQ q) → MinimalT g (marksQ q) →
      (High g).card=k → r+1≤(Resource g q).card → ∃ C:Config, Nonempty (Realization g q C))
    (g:Graph n) (q:Fin 4→Fin n)
    (ha:AdmissibleT g (marksQ q)) (hm:MinimalT g (marksQ q))
    (hh:(High g).card=k+1) (hr:r≤(Resource g q).card) (hn:k+5<n) :
    ∃ C:Config,Nonempty (Realization g q C) := by
  obtain ⟨u,a,b,P,e,ha',hm',hh',hr'⟩:=sharp_descent hb ha hm hh hn
  obtain ⟨C,⟨R⟩⟩ := prev _ _ ha' hm' hh' (by omega)
  have hl : (fusedHigh P).card<(High g).card := by
    have H := congrArg Finset.card (native_encode_counts e (fusedGraph g P.au P.ab) (projectedRoot P)).2
    rw [Finset.card_map] at H
    change (fusedHigh P).card = _ at H
    omega
  rcases loss_one_types ha hm P hl with (⟨da,db,mark⟩|⟨db,da,mark⟩)|⟨da,db,na,nb⟩
  · obtain ⟨i,_,R'⟩ := lift_arm P e C R a b (Or.inl ⟨rfl,rfl⟩) db da mark
    exact ⟨addArm C i,R'⟩
  · obtain ⟨i,_,R'⟩ := lift_arm P e C R b a (Or.inr ⟨rfl,rfl⟩) da db mark
    exact ⟨addArm C i,R'⟩
  · obtain ⟨_,side,R'⟩ := lift_split P e C R da db na nb
    exact ⟨splitCenter C side,R'⟩

/-- Every equality graph is exactly a bowtie with some of its marked
outer vertices extended by length-two arms and optionally its center
split into a three-vertex path. The root indexing is the original one.
All vertices and edges are covered by the typed realization. -/
theorem sharp13_realization (g:Graph 13) (q:Fin 4→Fin 13)
    (ha:AdmissibleT g (marksQ q)) (hm:MinimalT g (marksQ q))
    (hh:(High g).card=5) :
    ∃ C:Config,Nonempty (Realization g q C) := by
  have T7 : ∀ (g:Graph 7) (q:Fin 4→Fin 7), AdmissibleT g (marksQ q) →
      MinimalT g (marksQ q) → (High g).card=2 → 3≤(Resource g q).card →
      ∃ C:Config,Nonempty (Realization g q C) :=
    fun g q ha hm hh hR=>sharp_model_step FiveAllRootBound.five_any_tests_high_at_most_one
      rich_seed_model g q ha hm hh hR (by decide)
  have T9 : ∀ (g:Graph 9) (q:Fin 4→Fin 9), AdmissibleT g (marksQ q) →
      MinimalT g (marksQ q) → (High g).card=3 → 2≤(Resource g q).card →
      ∃ C:Config,Nonempty (Realization g q C) :=
    fun g q ha hm hh hR=>sharp_model_step SevenResidual.seven_high_at_most_two
      T7 g q ha hm hh hR (by decide)
  have T11 : ∀ (g:Graph 11) (q:Fin 4→Fin 11), AdmissibleT g (marksQ q) →
      MinimalT g (marksQ q) → (High g).card=4 → 1≤(Resource g q).card →
      ∃ C:Config,Nonempty (Realization g q C) :=
    fun g q ha hm hh hR=>sharp_model_step SevenResidual.nine_high_at_most_three
      T9 g q ha hm hh hR (by decide)
  exact sharp_model_step ElevenFinal.eleven_high_at_most_four T11 g q ha hm hh (Nat.zero_le _) (by decide)

#print axioms rich_seed_model
#print axioms sharp_model_step
#print axioms sharp13_realization
end
end LovaszMin.ExactFiveGrowth
