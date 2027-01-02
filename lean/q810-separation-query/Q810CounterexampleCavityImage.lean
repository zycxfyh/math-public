import Q810CounterexampleCavityGeometry
import Q810CounterexampleCavityMass
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace Q810.Counterexample
open Finset

/-- Nonempty cavity words index exactly the random (nonroot) variables. -/
noncomputable def wordDomain {n : ℕ} (Y : CoverData n)
    {x y : Fin n} (hxy : Y.G.Adj x y) : Finset (List BaseV) :=
  (nodes R (arcOf Y hxy)).erase []

noncomputable def wordImage {n : ℕ} (Y : CoverData n)
    {x y : Fin n} (hxy : Y.G.Adj x y) : Finset (Fin n) :=
  (wordDomain Y hxy).image (liftEnd Y x)

noncomputable def wordRetained {n : ℕ} (Y : CoverData n)
    {x y : Fin n} (hxy : Y.G.Adj x y) (S : Finset (Fin n)) : Finset (List BaseV) :=
  (wordDomain Y hxy).filter (fun p=>liftEnd Y x p∈S)

noncomputable def wordGoodCount {n : ℕ} (Y : CoverData n)
    {x y : Fin n} (hxy : Y.G.Adj x y) (S : Finset (Fin n)) : ℕ := by
  classical
  exact if avoidsFrontier R (arcOf Y hxy) (wordRetained Y hxy S)
    then (cluster R (arcOf Y hxy) (wordRetained Y hxy S)).card else 0

theorem wordDomain_inj {n : ℕ} (Y : CoverData n) {x y : Fin n}
    (hxy : Y.G.Adj x y) :
    Set.InjOn (liftEnd Y x) (wordDomain Y hxy : Set (List BaseV)) := by
  intro p hp q hq he
  have hp':p∈nodes R (arcOf Y hxy):=(Finset.mem_erase.mp hp).2
  have hq':q∈nodes R (arcOf Y hxy):=(Finset.mem_erase.mp hq).2
  obtain ⟨hpl,hpv⟩:=(nodes_valid_iff R (arcOf Y hxy) p).mp hp'
  obtain ⟨hql,hqv⟩:=(nodes_valid_iff R (arcOf Y hxy) q).mp hq'
  exact liftEnd_injective_short Y hxy hpv hqv hpl hql he

theorem root_not_wordImage {n : ℕ} (Y : CoverData n) {x y : Fin n}
    (hxy : Y.G.Adj x y) : x∉wordImage Y hxy := by
  intro h
  obtain ⟨p,hp,he⟩:=Finset.mem_image.mp h
  obtain ⟨hne,hmem⟩:=Finset.mem_erase.mp hp
  obtain ⟨hpl,hpv⟩:=(nodes_valid_iff R (arcOf Y hxy) p).mp hmem
  have hnil : validPath (arcOf Y hxy) [] := validPath_nil _
  have hp0:p=[]:=liftEnd_injective_short Y hxy hpv hnil hpl (by simp) he
  exact hne hp0

theorem parent_not_wordImage {n : ℕ} (Y : CoverData n) {x y : Fin n}
    (hxy : Y.G.Adj x y) : y∉wordImage Y hxy := by
  intro h
  obtain ⟨p,hp,he⟩:=Finset.mem_image.mp h
  have hmem: p∈nodes R (arcOf Y hxy):=(Finset.mem_erase.mp hp).2
  obtain ⟨hpl,hpv⟩:=(nodes_valid_iff R (arcOf Y hxy) p).mp hmem
  exact liftEnd_ne_parent_short Y hxy hpv hpl he

theorem wordRetained_inter_image {n : ℕ} (Y : CoverData n) {x y : Fin n}
    (hxy : Y.G.Adj x y) (S : Finset (Fin n)) :
    wordRetained Y hxy (S ∩ wordImage Y hxy) = wordRetained Y hxy S := by
  ext p
  simp only [wordRetained,Finset.mem_filter,Finset.mem_inter,wordImage]
  constructor
  · rintro ⟨hp,hs,_⟩
    exact ⟨hp,hs⟩
  · rintro ⟨hp,hs⟩
    exact ⟨hp,hs,Finset.mem_image.mpr ⟨p,hp,rfl⟩⟩

/-- Reindex exact uniform retention by a finite injection. -/
theorem avg_image_reindex {X Z : Type*} [DecidableEq X] [DecidableEq Z]
    (U : Finset X) (f : X→Z) (hf : Set.InjOn f (U : Set X))
    (g : Finset X→ℚ) :
    avg (U.image f) (fun S=>g (U.filter (fun x=>f x∈S)))=avg U g := by
  classical
  have hpre {S : Finset X} (hS:S⊆U) :
      U.filter (fun x=>f x∈S.image f)=S:=by
    ext x
    constructor
    · intro hx
      obtain ⟨hxu,hfx⟩:=Finset.mem_filter.mp hx
      obtain ⟨z,hz,hfe⟩:=Finset.mem_image.mp hfx
      have he:=hf (hS hz) hxu hfe
      exact he ▸ hz
    · intro hx
      exact Finset.mem_filter.mpr ⟨hS hx,Finset.mem_image.mpr ⟨x,hx,rfl⟩⟩
  have hsubinj : Set.InjOn (fun S : Finset X=>S.image f) (U.powerset : Set (Finset X)):=by
    intro S hS T hT he
    have hpreS:=hpre (Finset.mem_powerset.mp hS)
    have hpreT:=hpre (Finset.mem_powerset.mp hT)
    change S.image f=T.image f at he
    rw [he,hpreT] at hpreS
    exact hpreS.symm
  unfold avg
  rw [Finset.card_image_of_injOn hf,Finset.powerset_image,Finset.sum_image hsubinj]
  congr 1
  apply Finset.sum_congr rfl
  intro S hS
  rw [hpre (Finset.mem_powerset.mp hS)]

theorem avg_wordGoodCount {n : ℕ} (Y : CoverData n) {x y : Fin n}
    (hxy : Y.G.Adj x y) :
    avg (wordImage Y hxy) (fun S=>(wordGoodCount Y hxy S:ℚ)) =
      cleanMass (arcOf Y hxy) := by
  classical
  let g : Finset (List BaseV)→ℚ := fun S=>
    if avoidsFrontier R (arcOf Y hxy) S then ((cluster R (arcOf Y hxy) S).card:ℚ) else 0
  have hh:=avg_image_reindex (wordDomain Y hxy) (liftEnd Y x) (wordDomain_inj Y hxy) g
  change avg (wordImage Y hxy) (fun S=>g (wordRetained Y hxy S)) =
    avg (wordDomain Y hxy) g at hh
  unfold cleanMass
  change avg (wordImage Y hxy) (fun S=>(wordGoodCount Y hxy S:ℚ)) =
    avg (wordDomain Y hxy) g
  rw [←hh]
  congr 1
  funext S
  unfold wordGoodCount g
  split <;> simp_all

#print axioms wordDomain_inj
#print axioms root_not_wordImage
#print axioms parent_not_wordImage
#print axioms wordRetained_inter_image
#print axioms avg_image_reindex
#print axioms avg_wordGoodCount
end Q810.Counterexample
