import WildRamseyThreshold
import Mathlib.Combinatorics.SimpleGraph.Acyclic

namespace WildRamseyApexNeighbour
open Classical WildRamseyOrderedBlocks WildRamseySameColour WildRamseyThreshold
noncomputable section
variable {Y X : Type*}

/-- Non-induced embedding: an arbitrary apex vertex may be put at the
    common neighbour of all other vertices. It need not be universal in H. -/
theorem apex_extend (H : SimpleGraph Y) (G : SimpleGraph X) (a : Y) (v : X)
    (he : Embeds (H.induce {y | y≠a}) (G.induce (G.neighborSet v))) :
    Embeds H G := by
  obtain ⟨g,hgi,hga⟩ := he
  let f (y : Y) : X := if hy:y=a then v else (g ⟨y,hy⟩).val
  have hfa : f a=v := by simp [f]
  have hfn (y : Y) (hy:y≠a) : f y=(g ⟨y,hy⟩).val := by simp [f,hy]
  have hAdj (y : Y) (hy:y≠a) : G.Adj v (f y) := by
    rw [hfn y hy]
    exact (g ⟨y,hy⟩).property
  refine ⟨f,?_,?_⟩
  · intro x y h
    by_cases hx : x=a
    · subst x
      by_contra hy
      have hh := hAdj y (Ne.symm hy)
      rw [←h,hfa] at hh
      exact G.irrefl hh
    · by_cases hy : y=a
      · subst y
        have hh := hAdj x hx
        rw [h,hfa] at hh
        exact False.elim (G.irrefl hh)
      · have heq : g ⟨x,hx⟩=g ⟨y,hy⟩ :=
          Subtype.ext (by simpa [hfn x hx,hfn y hy] using h)
        exact congrArg Subtype.val (hgi heq)
  · intro x y hxy
    by_cases hx : x=a
    · subst x
      rw [hfa]
      exact hAdj y hxy.ne.symm
    · by_cases hy : y=a
      · subst y
        rw [hfa]
        exact (hAdj x hx).symm
      · rw [hfn x hx,hfn y hy]
        exact hga ⟨x,hx⟩ ⟨y,hy⟩ hxy

theorem apex_neighbour_free (H : SimpleGraph Y) (G : SimpleGraph X) (a : Y) (v : X)
    (hf : ¬Embeds H G) :
    ¬Embeds (H.induce {y | y≠a}) (G.induce (G.neighborSet v)) :=
  fun h=>hf (apex_extend H G a v h)

/-- Exact palette dropping on a chosen independent induced set. All
    remaining k colours are represented by a native Fin equivalence;
    diagonal receives an arbitrary placeholder, ignored by graph edges. -/
theorem independent_drop_colour (H : SimpleGraph Y) (k r : ℕ) (hk : 0<k)
    (hr : RamseyAt H k r) (c : X→X→Fin (k+1)) (hc : ∀x y,c x y=c y x)
    (i : Fin (k+1)) (f : Fin r→X) (hf : Function.Injective f)
    (havoid : ∀x y,x≠y→c (f x) (f y)≠i) :
    ∃ j : Fin (k+1),Embeds H (colourGraph c hc j) := by
  classical
  have heq : Fintype.card (Fin k)=Fintype.card {j : Fin (k+1) // j≠i} := by
    simp
  let e := Fintype.equivOfCardEq heq
  let c' (x y : Fin r) : Fin k :=
    if h:x≠y then e.symm ⟨c (f x) (f y),havoid x y h⟩ else ⟨0,hk⟩
  have hc' (x y : Fin r) : c' x y=c' y x := by
    by_cases h : x=y
    · subst y
      rfl
    · have h' : y≠x := Ne.symm h
      simp only [c',dif_pos h,dif_pos h']
      congr 1
      exact Subtype.ext (hc (f x) (f y))
  obtain ⟨j,g,hgi,hga⟩ := hr c' hc'
  refine ⟨(e j).val,f∘g,hf.comp hgi,?_⟩
  intro x y hxy
  have hg := hga x y hxy
  have hneq : g x≠g y := hg.1
  refine ⟨fun h=>hneq (hf h),?_⟩
  have he := congrArg (fun z=> (e z).val) hg.2
  simpa [c',hneq] using he

#print axioms apex_extend
#print axioms apex_neighbour_free
#print axioms independent_drop_colour
end
end WildRamseyApexNeighbour
