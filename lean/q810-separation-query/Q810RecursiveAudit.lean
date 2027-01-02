import Q810Recursive

namespace Q810
open SimpleGraph

def pairShore : Finset (Fin 2) := {0}

theorem pairShore_subsingleton : Subsingleton (Part pairShore) := by
  constructor
  intro x y
  apply Subtype.ext
  have hx : x.val = 0 := by simpa [pairShore] using x.property
  have hy : y.val = 0 := by simpa [pairShore] using y.property
  exact hx.trans hy.symm

theorem pairOpposite_subsingleton : Subsingleton (Part (opposite pairShore)) := by
  constructor
  intro x y
  apply Subtype.ext
  have hx : x.val ≠ 0 := by simpa [pairShore] using x.property
  have hy : y.val ≠ 0 := by simpa [pairShore] using y.property
  have hx' : x.val = 1 := by
    apply Fin.ext
    have hx2 : x.val.val < 2 := x.val.isLt
    have hx0 : x.val.val ≠ 0 := fun h => hx (Fin.ext h)
    omega
  have hy' : y.val = 1 := by
    apply Fin.ext
    have hy2 : y.val.val < 2 := y.val.isLt
    have hy0 : y.val.val ≠ 0 := fun h => hy (Fin.ext h)
    omega
  exact hx'.trans hy'.symm

theorem pair_top_split : SplitCertificate 1 (⊤ : SimpleGraph (Fin 2)) := by
  apply Or.inr
  refine ⟨pairShore,0,1,by decide,by decide,Or.inl ?_,
    pairShore_subsingleton,pairOpposite_subsingleton⟩
  intro x y hx hy
  exact fun e => hy (e ▸ hx)

theorem pair_bot_split : SplitCertificate 1 (⊥ : SimpleGraph (Fin 2)) := by
  apply Or.inr
  refine ⟨pairShore,0,1,by decide,by decide,Or.inr ?_,
    pairShore_subsingleton,pairOpposite_subsingleton⟩
  intro x y hx hy h
  exact h

theorem pair_top_closest : ClosestOneToggle (⊤ : SimpleGraph (Fin 2)) :=
  closest_of_D _ (good_of_split 1 _ pair_top_split).1 0 1 (by decide)

theorem pair_bot_closest : ClosestOneToggle (⊥ : SimpleGraph (Fin 2)) :=
  closest_of_D _ (good_of_split 1 _ pair_bot_split).1 0 1 (by decide)

theorem singleton_no_toggle_endpoints : ¬ ∃ u v : Fin 1, u ≠ v := by decide

theorem singleton_no_original_competitor : ¬ ClosestOneToggle (⊥ : SimpleGraph (Fin 1)) :=
  no_closest_subsingleton _ inferInstance

theorem pair_bot_no_self_competitor : ¬ ∃ u v : Fin 2, u ≠ v ∧
    ∀ H : SimpleGraph (Fin 2), distance (⊥ : SimpleGraph (Fin 2))
      (edgeToggle ⊥ u v) ≤ distance ⊥ H :=
  no_closest_including_self _

end Q810
