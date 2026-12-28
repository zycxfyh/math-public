import LovaszFourSevenUniqueStrong

namespace LovaszMin.FourSevenUniqueUnion
open Classical FourSmall BasisCatalog FourSevenThreeRoots
noncomputable section

def Outside {N : Nat} (g : Graph N) (ms : Fin 3→Fin N→Fin N) (u v : Fin N) : Prop :=
  g.adj u v=true ∧ ∀ i,ms i u≠v

/-- If two distinct retained colours use the same edge, the available
partner image loses one entry. When the actual degree meets the total
colour capacity, an edge outside the three-colour union is necessary. -/
theorem duplicate_requires_outside {N : Nat} {g : Graph N} {r : Fin 3→Fin N}
    {ms : Fin 3→Fin N→Fin N} (hM : ∀ i,Matching g (some (r i)) (ms i))
    {u v : Fin N} (he : g.adj u v=true)
    {i j : Fin 3} (hne : i≠j) (hi : ms i u=v) (hj : ms j u=v)
    (hcap : (Finset.univ.filter (fun k=>r k≠u)).card≤degree g u) :
    ∃ w,Outside g ms u w := by
  by_contra hn
  let S : Finset (Fin 3) := Finset.univ.filter (fun k=>r k≠u)
  have hiS : i∈S := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    intro h
    exact (adj_ne he) (((hM i).1 _ (congrArg some h)).symm.trans hi)
  have hjS : j∈S := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    intro h
    exact (adj_ne he) (((hM j).1 _ (congrArg some h)).symm.trans hj)
  have cover : Finset.univ.filter (fun w=>g.adj u w=true) ⊆
      (S.erase i).image (fun k=>ms k u) := by
    intro w hw
    have hadj := (Finset.mem_filter.mp hw).2
    obtain ⟨k,hk⟩ : ∃ k,ms k u=w := by
      by_contra hx
      exact hn ⟨w,hadj,fun k hk=>hx ⟨k,hk⟩⟩
    by_cases h:k=i
    · subst k
      exact Finset.mem_image.mpr ⟨j,Finset.mem_erase.mpr ⟨hne.symm,hjS⟩,
        hj.trans (hi.symm.trans hk)⟩
    · have hS : k∈S := by
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _,?_⟩
        intro h'
        exact (adj_ne hadj) (((hM k).1 _ (congrArg some h')).symm.trans hk)
      exact Finset.mem_image.mpr ⟨k,Finset.mem_erase.mpr ⟨h,hS⟩,hk⟩
  have hc := (Finset.card_le_card cover).trans Finset.card_image_le
  rw [←degree_eq_filter_card] at hc
  have h := Finset.card_erase_add_one hiS
  change S.card≤degree g u at hcap
  omega

def unionThree {N : Nat} {g : Graph N} {r : Fin 3→Fin N}
    {ms : Fin 3→Fin N→Fin N} (hM : ∀ i,Matching g (some (r i)) (ms i)) : Graph N where
  adj u v := decide (u≠v ∧ ∃ i,ms i u=v)
  symm u v := by
    have h : (u≠v ∧ ∃ i,ms i u=v) ↔ (v≠u ∧ ∃ i,ms i v=u) := by
      constructor
      · rintro ⟨hne,i,he⟩
        exact ⟨hne.symm,i,mate_symm (hM i) hne he⟩
      · rintro ⟨hne,i,he⟩
        exact ⟨hne.symm,i,mate_symm (hM i) hne he⟩
    simp only [h]
  loopless u := by simp

theorem unionThree_adj {N : Nat} {g : Graph N} {r : Fin 3→Fin N}
    {ms : Fin 3→Fin N→Fin N} (hM : ∀ i,Matching g (some (r i)) (ms i))
    (u v : Fin N) :
    (unionThree hM).adj u v=true ↔ u≠v ∧ ∃ i,ms i u=v := by
  simp [unionThree]

theorem unionThree_sub {N : Nat} {g : Graph N} {r : Fin 3→Fin N}
    {ms : Fin 3→Fin N→Fin N} (hM : ∀ i,Matching g (some (r i)) (ms i))
    {u v : Fin N} (he : (unionThree hM).adj u v=true) : g.adj u v=true := by
  obtain ⟨hne,i,hi⟩ := (unionThree_adj hM u v).mp he
  have hd : some (r i)≠some u := by
    intro h
    exact hne (((hM i).1 _ h).symm.trans hi)
  simpa [hi] using (hM i).2 u hd |>.2.2

theorem unionThree_matching {N : Nat} {g : Graph N} {r : Fin 3→Fin N}
    {ms : Fin 3→Fin N→Fin N} (hM : ∀ i,Matching g (some (r i)) (ms i)) (i : Fin 3) :
    Matching (unionThree hM) (some (r i)) (ms i) := by
  refine ⟨(hM i).1,?_⟩
  intro u hu
  obtain ⟨hd,hi,he⟩ := (hM i).2 u hu
  exact ⟨hd,hi,(unionThree_adj hM u (ms i u)).mpr ⟨adj_ne he,i,rfl⟩⟩

theorem unionThree_minimal {N : Nat} {g : Graph N} {r : Fin 3→Fin N}
    {ms : Fin 3→Fin N→Fin N} (hM : ∀ i,Matching g (some (r i)) (ms i))
    (hUnique : ∀ i m,Matching g (some (r i)) m→m=ms i) :
    Minimal (unionThree hM) (BasisCatalog.marks r) := by
  intro u v he
  obtain ⟨hne,i,hi⟩ := (unionThree_adj hM u v).mp he
  refine ⟨i,?_⟩
  rintro ⟨m,hm⟩
  have hm' := matching_remove_original hm
  have hOrig : Matching g (some (r i)) m := by
    refine ⟨hm'.1,?_⟩
    intro x hx
    obtain ⟨hd,hi,he⟩ := hm'.2 x hx
    exact ⟨hd,hi,unionThree_sub hM he⟩
  have hEq := hUnique i m hOrig
  subst m
  have hret : some (r i)≠some u := by
    intro h
    exact hne (((hM i).1 _ h).symm.trans hi)
  have hh := (hm.2 u hret).2.2
  rw [hi] at hh
  simp [removeEdge] at hh

/-- Three uniquely matched distinct roots covering all edges in their
union, with no repeated colour edge, would form a core of order 1 or 3.
It therefore cannot occur on seven labels. -/
theorem unionThree_no_single_color7 {g : Graph 7} {r : Fin 3→Fin 7}
    {ms : Fin 3→Fin 7→Fin 7} (hM : ∀ i,Matching g (some (r i)) (ms i))
    (hUnique : ∀ i m,Matching g (some (r i)) m→m=ms i)
    (hs : ∀ u v,g.adj u v=true→∀ i j,ms i u=v→ms j u=v→i=j) : False := by
  have hS : SingleColor (unionThree hM) ms := by
    intro u v he i j hi hj
    exact hs u v (unionThree_sub hM he) i j hi hj
  have h := core_shape_unrestricted (unionThree_minimal hM hUnique)
    (unionThree_matching hM) hS
  omega

#print axioms duplicate_requires_outside
#print axioms unionThree_minimal
#print axioms unionThree_no_single_color7
end
end LovaszMin.FourSevenUniqueUnion
