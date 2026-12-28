import LovaszFourSevenUniqueUnion

namespace LovaszMin.FourSevenHighUnique
open Classical FourSmall FourSmallGeneral FourSevenThreeRoots FourSevenUniqueStrong FourSevenUniqueUnion
noncomputable section

theorem outside_symmetric {N : Nat} {g : Graph N} {r : Fin 3→Fin N}
    {ms : Fin 3→Fin N→Fin N} (hM : ∀ i,Matching g (some (r i)) (ms i))
    {u v : Fin N} (h : Outside g ms u v) : Outside g ms v u := by
  refine ⟨BasisCatalog.adj_symm h.1,?_⟩
  intro i he
  exact h.2 i (BasisCatalog.mate_symm (hM i) (BasisCatalog.adj_ne h.1).symm he)

theorem outside_forced_by_omitted {g : Graph 7} {q : Fin 4→Fin 7}
    {ms : Fin 4→Fin 7→Fin 7} (hm : MinimalT g (some∘q))
    (hM : ∀ i,Matching g (some (q i)) (ms i))
    (k : Fin 4) {u v : Fin 7}
    (ho : Outside g (fun i : Fin 3=>ms (k.succAbove i)) u v) :
    ¬Perfect (removeEdge g u v) (some (q k)) := by
  obtain ⟨i,hi⟩ := hm u v ho.1
  have hEq : i=k := by
    by_contra h
    obtain ⟨j,hj⟩ := Fin.exists_succAbove_eq h
    have hmate := forced_orientation hi (hM i)
    exact ho.2 j (by simpa [hj] using hmate)
  simpa [hEq] using hi

theorem outside_single_undirected {g : Graph 7} {q : Fin 4→Fin 7}
    {ms : Fin 4→Fin 7→Fin 7} (hm : MinimalT g (some∘q))
    (hM : ∀ i,Matching g (some (q i)) (ms i))
    (k : Fin 4) {alt : Fin 7→Fin 7} (halt : Matching g (some (q k)) alt)
    (hne : ms k≠alt) {u v x y : Fin 7}
    (h₁ : Outside g (fun i : Fin 3=>ms (k.succAbove i)) u v)
    (h₂ : Outside g (fun i : Fin 3=>ms (k.succAbove i)) x y) :
    (u=x∧v=y)∨(u=y∧v=x) := by
  let S := FourSevenSelection.ForcedLows g (q k) (ms k)
  have hS : S.card≤1 := FourSevenSelection.forced_lows_le_one (hM k) halt hne
  have repr (a b : Fin 7) (ho : Outside g (fun i : Fin 3=>ms (k.succAbove i)) a b) :
      ∃ l∈S,(a=l∧b=ms k l)∨(a=ms k l∧b=l) := by
    have aux (a b : Fin 7) (hab : a<b)
        (ho : Outside g (fun i : Fin 3=>ms (k.succAbove i)) a b) :
        a∈S ∧ ms k a=b := by
      have hf := outside_forced_by_omitted hm hM k ho
      have he := forced_orientation hf (hM k)
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa [he] using hab,by simpa [he] using hf⟩,he⟩
    rcases lt_or_gt_of_ne (BasisCatalog.adj_ne ho.1) with h|h
    · obtain ⟨hl,he⟩ := aux a b h ho
      exact ⟨a,hl,Or.inl ⟨rfl,he.symm⟩⟩
    · obtain ⟨hl,he⟩ := aux b a h (outside_symmetric (fun i=>hM (k.succAbove i)) ho)
      exact ⟨b,hl,Or.inr ⟨he.symm,rfl⟩⟩
  obtain ⟨a,ha,hA⟩ := repr u v h₁
  obtain ⟨b,hb,hB⟩ := repr x y h₂
  have he := Finset.card_le_one.mp hS a ha b hb
  subst b
  rcases hA with ⟨hu,hv⟩|⟨hu,hv⟩ <;> rcases hB with ⟨hx,hy⟩|⟨hx,hy⟩
  · exact Or.inl ⟨hu.trans hx.symm,hv.trans hy.symm⟩
  · exact Or.inr ⟨hu.trans hy.symm,hv.trans hx.symm⟩
  · exact Or.inr ⟨hu.trans hy.symm,hv.trans hx.symm⟩
  · exact Or.inl ⟨hu.trans hx.symm,hv.trans hy.symm⟩

theorem high_unique_root7 {g : Graph 7} {q : Fin 4→Fin 7}
    (hq : Function.Injective q) (hm : MinimalT g (some∘q))
    {ms : Fin 4→Fin 7→Fin 7} (hM : ∀ i,Matching g (some (q i)) (ms i))
    (hh : 4≤(High g).card) :
    ∃ k : Fin 4,3≤degree g (q k) ∧
      ∀ m,Matching g (some (q k)) m→m=ms k := by
  classical
  have hdeg := noleaf_min_degree_two hq hm hM hh
  by_contra hn
  have hR : (RootSet q).card=4 := by
    rw [RootSet,Finset.card_image_of_injective _ hq]
    simp
  have hsum := Finset.card_union_add_card_inter (High g) (RootSet q)
  have hunion := Finset.card_le_univ (High g∪RootSet q)
  simp only [Fintype.card_fin] at hunion
  have hinter : 0<(High g∩RootSet q).card := by omega
  obtain ⟨w,hw⟩ := Finset.card_pos.mp hinter
  obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hw).2
  have hk : 3≤degree g (q k) := (Finset.mem_filter.mp (Finset.mem_inter.mp hw).1).2
  have hAlt : ∃ m,Matching g (some (q k)) m∧m≠ms k := by
    by_contra h
    exact hn ⟨k,hk,fun m hM'=>Classical.byContradiction (fun hn'=>h ⟨m,hM',hn'⟩)⟩
  obtain ⟨alt,halt,hne⟩ := hAlt
  have hUnique (i : Fin 4) (hi : i≠k) : ∀ m,Matching g (some (q i)) m→m=ms i := by
    intro m h
    by_contra he
    exact two_nonunique_impossible_high7 hq hm hM hh hdeg hi h halt (fun hEq=>he hEq.symm) hne.symm
  let r := q∘k.succAbove
  let m3 := ms∘k.succAbove
  have hr : Function.Injective r := hq.comp Fin.succAbove_right_injective
  have hm3 (i : Fin 3) : Matching g (some (r i)) (m3 i) := hM (k.succAbove i)
  have hu3 (i : Fin 3) : ∀ m,Matching g (some (r i)) m→m=m3 i :=
    hUnique (k.succAbove i) (Fin.succAbove_ne _ _)
  have hR3 : (ThreeRoots r).card=3 := by
    rw [ThreeRoots,Finset.card_image_of_injective _ hr]
    simp
  have hsub : High g⊆(ThreeRoots r)ᶜ := by
    intro u hu
    apply Finset.mem_compl.mpr
    intro h
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp h
    have hh' : 3≤degree g (q (k.succAbove i)) := by
      change q (k.succAbove i)=u at hi
      rw [hi]
      exact (Finset.mem_filter.mp hu).2
    exact hn ⟨k.succAbove i,hh',hUnique _ (Fin.succAbove_ne _ _)⟩
  have hc := Finset.card_add_card_compl (ThreeRoots r)
  rw [hR3] at hc
  simp only [Fintype.card_fin] at hc
  have hEq : High g=(ThreeRoots r)ᶜ := Finset.eq_of_subset_of_card_le hsub (by omega)
  have cap (u : Fin 7) : (Finset.univ.filter (fun i=>r i≠u)).card≤degree g u := by
    by_cases h:u∈ThreeRoots r
    · obtain ⟨i,_,hi⟩ := Finset.mem_image.mp h
      have hs : Finset.univ.filter (fun j=>r j≠u)⊆Finset.univ.erase i := by
        intro j hj
        exact Finset.mem_erase.mpr ⟨fun e=>(Finset.mem_filter.mp hj).2 ((congrArg r e).trans hi),Finset.mem_univ _⟩
      have hc := Finset.card_le_card hs
      rw [Finset.card_erase_of_mem (Finset.mem_univ i)] at hc
      simp only [Finset.card_univ,Fintype.card_fin] at hc
      exact hc.trans (hdeg u)
    · have hH : u∈High g := by rw [hEq];exact Finset.mem_compl.mpr h
      have hd := (Finset.mem_filter.mp hH).2
      have hc := Finset.card_le_univ (Finset.univ.filter (fun i=>r i≠u))
      simp only [Fintype.card_fin] at hc
      exact hc.trans hd
  apply unionThree_no_single_color7 hm3 hu3
  intro u v he i j hi hj
  by_contra hne'
  have huv := BasisCatalog.adj_ne he
  obtain ⟨x,hx⟩ := duplicate_requires_outside hm3 he hne' hi hj (cap u)
  obtain ⟨y,hy⟩ := duplicate_requires_outside hm3 (BasisCatalog.adj_symm he) hne'
    (BasisCatalog.mate_symm (hm3 i) huv hi) (BasisCatalog.mate_symm (hm3 j) huv hj) (cap v)
  have hs := outside_single_undirected hm hM k halt hne.symm hx hy
  rcases hs with h|h
  · exact huv h.1
  · exact hx.2 i (hi.trans h.2.symm)

#print axioms outside_forced_by_omitted
#print axioms outside_single_undirected
#print axioms high_unique_root7
end
end LovaszMin.FourSevenHighUnique
