import WildRamseyOrderedBlocks

namespace WildRamseySameColour
open Classical WildRamseySparse WildRamseyRootedStrip WildRamseyOrderedBlocks
noncomputable section
variable {Y X : Type*} [Fintype Y] [DecidableEq Y] [Fintype X] [DecidableEq X]

/-- Symmetric complete-graph edge coloring, with arbitrary diagonal labels
    ignored by the actual simple color graph. -/
def colourGraph {k : ℕ} (c : X→X→Fin k) (hc : ∀x y,c x y=c y x) (i : Fin k) :
    SimpleGraph X where
  Adj x y := x≠y ∧ c x y=i
  symm := ⟨fun x y h=>⟨h.1.symm,(hc x y).symm.trans h.2⟩⟩
  loopless := ⟨fun _ h=>h.1 rfl⟩

def RamseyAt (H : SimpleGraph Y) (k n : ℕ) : Prop :=
  ∀ c : Fin n→Fin n→Fin k,∀ hc : ∀x y,c x y=c y x,
    ∃ i : Fin k,Embeds H (colourGraph c hc i)

/-- An injectively embedded complete graph on t+1 vertices is an actual
    rooted clique in precisely the support used by the deletion theorem. -/
theorem complete_embeds_support (G : SimpleGraph X) (out : X→Finset X) (t : ℕ)
    (he : Embeds (SimpleGraph.completeGraph (Fin (t+1))) (survive G out)) :
    ∃ v : X,v∈support G out t := by
  obtain ⟨f,hf,ha⟩ := he
  let A := ((Finset.univ : Finset (Fin (t+1))).erase 0).image f
  have hcard : A.card=t := by
    dsimp [A]
    rw [Finset.card_image_of_injective _ hf,Finset.card_erase_of_mem (Finset.mem_univ _)]
    simp
  refine ⟨f 0,mem_support.mpr ⟨A,mem_family.mpr ⟨hcard,?_,?_,?_⟩⟩⟩
  · intro hh
    obtain ⟨x,hx,heq⟩ := Finset.mem_image.mp hh
    exact (Finset.mem_erase.mp hx).1 (hf heq)
  · intro x hx
    obtain ⟨a,ha',rfl⟩ := Finset.mem_image.mp hx
    exact ha 0 a ((SimpleGraph.top_adj 0 a).mpr (Finset.mem_erase.mp ha').1.symm)
  · intro x hx y hy hxy
    obtain ⟨a,ha',rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b,hb',rfl⟩ := Finset.mem_image.mp hy
    exact ha a b ((SimpleGraph.top_adj a b).mpr (fun h=>hxy (congrArg f h)))

/-- Same-colour finite Ramsey transfer. The colour count is unchanged:
    one deletes an oriented cover from each colour separately, then uses a
    large independent vertex set for the union of all those covers. -/
theorem same_colour_transfer (H : SimpleGraph Y) (t k r : ℕ) (ht : 0<t)
    (hr : 0<r) (ho : Ordered H t Finset.univ)
    (hRamsey : RamseyAt (SimpleGraph.completeGraph (Fin (t+1))) k r) :
    RamseyAt H k ((2*(k*((Fintype.card Y-1)*t))+1)*(r-1)+1) := by
  intro c hc
  by_contra hn
  push_neg at hn
  let n := (2*(k*((Fintype.card Y-1)*t))+1)*(r-1)+1
  let d := (Fintype.card Y-1)*t
  have hD (i : Fin k) :
      ∃ out : Fin n→Finset (Fin n),Bounded out t (Fintype.card Y) ∧
        ∀v,v∉support (colourGraph c hc i) out t :=
    sparse_delete_ordered H (colourGraph c hc i) t ht ho (hn i)
  let out (i : Fin k) := Classical.choose (hD i)
  have hb (i : Fin k) : Bounded (out i) t (Fintype.card Y) :=
    (Classical.choose_spec (hD i)).1
  have hfree (i : Fin k) (v : Fin n) : v∉support (colourGraph c hc i) (out i) t :=
    (Classical.choose_spec (hD i)).2 v
  let U (x : Fin n) : Finset (Fin n) := Finset.univ.biUnion (fun i : Fin k=>out i x)
  have hU (x : Fin n) : (U x).card≤k*d := by
    calc
      (U x).card ≤ ∑ i : Fin k,(out i x).card := Finset.card_biUnion_le
      _ ≤ ∑ _i : Fin k,d := Finset.sum_le_sum (fun i _=>hb i x)
      _ = k*d := by simp
  obtain ⟨T,_,hT,hind⟩ := sparse_independent U (k*d) hU Finset.univ
  have hineq : n≤(2*(k*d)+1)*T.card := by simpa using hT
  have hrT : r≤T.card := by
    by_contra h
    have hle : T.card≤r-1 := by omega
    have hh := Nat.mul_le_mul_left (2*(k*d)+1) hle
    have hnot := hineq.trans hh
    change (2*(k*d)+1)*(r-1)+1≤(2*(k*d)+1)*(r-1) at hnot
    omega
  obtain ⟨S,hST,hSc⟩ : ∃ S⊆T,S.card=r := Finset.exists_subset_card_eq hrT
  have heq : Fintype.card (Fin r)=Fintype.card {x : Fin n // x∈S} := by simp [hSc]
  let e := Fintype.equivOfCardEq heq
  let f (x : Fin r) : Fin n := (e x).val
  have hfi : Function.Injective f := fun x y h=>e.injective (Subtype.ext h)
  have hfT (x : Fin r) : f x∈T := hST (e x).property
  let c' (x y : Fin r) := c (f x) (f y)
  have hc' (x y : Fin r) : c' x y=c' y x := hc (f x) (f y)
  obtain ⟨i,g,hgi,hga⟩ := hRamsey c' hc'
  have hcE : Embeds (SimpleGraph.completeGraph (Fin (t+1)))
        (survive (colourGraph c hc i) (out i)) := by
    refine ⟨f∘g,hfi.comp hgi,?_⟩
    intro x y hxy
    have h := hga x y hxy
    have hne : f (g x)≠f (g y) := fun hh=>h.1 (hfi hh)
    have hno := hind _ (hfT (g x)) _ (hfT (g y)) hne
    refine ⟨⟨hne,h.2⟩,?_,?_⟩
    · intro hh
      exact hno ⟨hne,Or.inl (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hh⟩)⟩
    · intro hh
      exact hno ⟨hne,Or.inr (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hh⟩)⟩
  obtain ⟨v,hv⟩ := complete_embeds_support (colourGraph c hc i) (out i) t hcE
  exact hfree i v hv

#print axioms complete_embeds_support
#print axioms same_colour_transfer
#check same_colour_transfer
end
end WildRamseySameColour
