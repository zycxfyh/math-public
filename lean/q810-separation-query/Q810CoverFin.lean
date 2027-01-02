import Q810CoverVoltage
import Mathlib.Data.Fintype.EquivFin

namespace Q810.Counterexample.CoverFin
open CoverWord CoverVoltage

/-- The exact native finite high-girth witness required by the original case.
The cardinal is abstract, never enumerated. -/
theorem cover_exists : CoverExistenceGoal := by
  classical
  let L := girthBound
  letI : Finite (Sheet L) := sheet_finite L
  letI : Fintype (Sheet L) := Fintype.ofFinite _
  let n := Fintype.card (Vertex L)
  let e : Vertex L ≃ Fin n := Fintype.equivFin _
  let VGraph := liftGraph base L
  let G : SimpleGraph (Fin n) :=
    { Adj := fun x y => VGraph.Adj (e.symm x) (e.symm y)
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun _ h => VGraph.irrefl h⟩ }
  let typ (x : Fin n) : BaseV := (e.symm x).1
  let root : Fin n := e (16, Equiv.refl (Word L))
  refine ⟨n,⟨⟨G,typ,root,?_,?_,?_,?_⟩⟩⟩
  · simp [root,typ]
  · intro x y h
    exact lift_map_adj h
  · intro x z hz
    obtain ⟨y,hy,hu⟩ := lift_neighbor (e.symm x) z hz
    refine ⟨e y, ⟨?_,?_⟩, ?_⟩
    · change VGraph.Adj (e.symm x) (e.symm (e y))
      simpa only [Equiv.symm_apply_apply] using hy.1
    · change (e.symm (e y)).1 = z
      simpa only [Equiv.symm_apply_apply] using hy.2
    · intro q hq
      apply e.symm.injective
      rw [Equiv.symm_apply_apply]
      exact hu (e.symm q) ⟨hq.1,hq.2⟩
  · intro x p hp
    let f : G →g VGraph := ⟨e.symm,fun h => h⟩
    have hf : Function.Injective f := e.symm.injective
    have hcyc : (p.map f).IsCycle :=
      (SimpleGraph.Walk.isCycle_map_iff_of_injective (f := f) hf).mpr hp
    have hg := high_girth base L (e.symm x) (p.map f) hcyc
    simpa only [SimpleGraph.Walk.length_map] using hg

end Q810.Counterexample.CoverFin
