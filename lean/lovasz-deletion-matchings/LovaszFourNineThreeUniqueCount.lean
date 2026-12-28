import LovaszFourNineUnique

/- UNCOMPILED candidate: exact incidence-overlap count and sharp U=2
degree/forced-edge profile, the first formal step of the independently
math-reviewed stronger U>=3 argument. Does NOT prove Hamilton path,
chord flip, residual cycle, U>=3, or n9 exclusion. -/
namespace LovaszMin.FourNineThreeUniqueCount
open FourNineReduction FourNineCNF FourNineUnique
open scoped BigOperators
open Classical
noncomputable section

abbrev Edge := Sym2 W9

def multiplicity {α : Type*} [DecidableEq α] (F : Test→Finset α) (e : α) : Nat :=
  (Finset.univ.filter fun i=>e∈F i).card

def overlap {α : Type*} [DecidableEq α] (F : Test→Finset α) : Nat :=
  ∑ e∈fourUnion F,(multiplicity F e-1)

theorem mem_union_iff_multiplicity_pos {α : Type*} [DecidableEq α]
    (F : Test→Finset α) (e : α) : e∈fourUnion F ↔ 0<multiplicity F e := by
  rw [mem_fourUnion]
  rw [multiplicity,Finset.card_pos]
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  · rintro ⟨i,hi⟩
    exact ⟨i,(Finset.mem_filter.mp hi).2⟩

theorem incidence_sum {α : Type*} [DecidableEq α] (F : Test→Finset α) :
    (∑ i : Test,(F i).card)=∑ e∈fourUnion F,multiplicity F e := by
  have hf (i : Test) : (fourUnion F).filter (fun e=>e∈F i)=F i := by
    ext e
    simp only [Finset.mem_filter]
    exact ⟨fun h=>h.2,fun h=>⟨(mem_fourUnion F e).mpr ⟨i,h⟩,h⟩⟩
  calc
    _ = ∑ i : Test,∑ e∈fourUnion F,(if e∈F i then 1 else 0 : Nat) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_boole,hf]
      rfl
    _ = ∑ e∈fourUnion F,∑ i : Test,(if e∈F i then 1 else 0 : Nat) := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro e _
      rw [Finset.sum_boole]
      rfl

/-- Each counted edge contributes one plus its duplicated incidences. -/
theorem incidence_exact {α : Type*} [DecidableEq α] (F : Test→Finset α) :
    (∑ i : Test,(F i).card)=(fourUnion F).card+overlap F := by
  rw [incidence_sum]
  calc
    _ = ∑ e∈fourUnion F, (1+(multiplicity F e-1)) := by
      apply Finset.sum_congr rfl
      intro e he
      have hp := (mem_union_iff_multiplicity_pos F e).mp he
      omega
    _ = _ := by rw [Finset.sum_add_distrib]; simp [overlap]

theorem overlap_ge_one_edge {α : Type*} [DecidableEq α] (F : Test→Finset α)
    (e : α) (hp : 1≤multiplicity F e) : multiplicity F e-1≤overlap F := by
  have he := (mem_union_iff_multiplicity_pos F e).mpr (by omega)
  unfold overlap
  exact Finset.single_le_sum (f:=fun x=>multiplicity F x-1) (fun _ _=>Nat.zero_le _) he

theorem overlap_ge_two_edges {α : Type*} [DecidableEq α] (F : Test→Finset α)
    {a b : α} (hne : a≠b) (ha : 1≤multiplicity F a) (hb : 1≤multiplicity F b) :
    (multiplicity F a-1)+(multiplicity F b-1)≤overlap F := by
  have ha' := (mem_union_iff_multiplicity_pos F a).mpr (by omega)
  have hb' := (mem_union_iff_multiplicity_pos F b).mpr (by omega)
  have hs : ({a,b}:Finset α)⊆fourUnion F := by
    intro x hx
    have hx' : x=a∨x=b := by simpa using hx
    rcases hx' with rfl|rfl <;> assumption
  have h := Finset.sum_le_sum_of_subset (f:=fun e=>multiplicity F e-1) hs
  simpa [overlap,hne] using h

theorem force_edges_native_exact {g : Graph 9} {ms : Test→W9→W9}
    (hmin : MinimalT g fixed9) (hm : ∀ i,Matching g (fixed9 i) (ms i)) :
    (decode g).edgeFinset=fourUnion (forceEdges g ms) := by
  apply Finset.Subset.antisymm (native_edges_covered hmin hm)
  intro e he
  obtain ⟨i,hi⟩ := (mem_fourUnion (forceEdges g ms) e).mp he
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hi
  have hl := (Finset.mem_filter.mp ha).2.1
  have hr : fixed9 i≠some a := by
    intro h
    have hfix := (hm i).1 a h
    rw [hfix] at hl
    exact (lt_irrefl _) hl
  exact SimpleGraph.mem_edgeFinset.mpr ((hm i).2 a hr).2.2

theorem leaf_forced_multiplicity {g : Graph 9} {ms : Test→W9→W9}
    (hm : ∀ i,Matching g (fixed9 i) (ms i)) {v w : W9}
    (h : BasisCatalog.Leaf g v w) :
    3≤multiplicity (forceEdges g ms) s(v,w) := by
  let R : Finset Test := Finset.univ.filter fun i=>root9 i=v
  let T : Finset Test := Finset.univ.filter fun i=>root9 i≠v
  have hR : R.card≤1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    exact root9_injective ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
  have htotal : R.card+T.card=4 := by
    have he := Finset.card_filter_add_card_filter_not (s:=Finset.univ)
      (p:=fun i : Test=>root9 i=v)
    simpa [R,T] using he
  have hsubset : T⊆Finset.univ.filter (fun i=>s(v,w)∈forceEdges g ms i) := by
    intro i hi
    have hr := (Finset.mem_filter.mp hi).2
    have hf := leaf_forces_both_orientations h hr
    have hne := BasisCatalog.adj_ne ((h w).mpr rfl)
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    rcases lt_or_gt_of_ne hne with hl|hl
    · exact forced_edge_mem (hm i) hl hf.1
    · rw [Sym2.eq_swap]
      exact forced_edge_mem (hm i) hl hf.2
  have hc := Finset.card_le_card hsubset
  change T.card≤multiplicity (forceEdges g ms) s(v,w) at hc
  omega

def LeafSet (g : Graph 9) : Finset W9 := Finset.univ.filter fun v=>degree g v=1

/-- Linear degree arithmetic without assuming each non-high vertex
has degree exactly two. -/
theorem degree_sum_leaf_lower (g : Graph 9) (hp : ∀ v : W9,1≤degree g v) :
    18+(High9 g).card≤(∑ v : W9,degree g v)+(LeafSet g).card := by
  have h : (∑ v : W9,(2+(if 3≤degree g v then 1 else 0)))≤
      ∑ v : W9,(degree g v+(if degree g v=1 then 1 else 0)) := by
    apply Finset.sum_le_sum
    intro v _
    by_cases h3 : 3≤degree g v
    · have hn : degree g v≠1 := by omega
      simp [h3,hn] <;> omega
    · by_cases h1 : degree g v=1
      · simp [h3,h1]
      · have hp' := hp v
        simp [h3,h1]; omega
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_boole,Finset.sum_boole] at h
  simpa [High9,LeafSet] using h

theorem three_leaves_two_incident_edges {g : Graph 9} (h3 : 3≤(LeafSet g).card) :
    ∃ a b c d : W9,BasisCatalog.Leaf g a b ∧ BasisCatalog.Leaf g c d ∧
      s(a,b)≠s(c,d) := by
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0<(LeafSet g).card by omega)
  obtain ⟨b,hb⟩ := degree_one_has_leaf (Finset.mem_filter.mp ha).2
  have hex : ∃ c∈LeafSet g,c∉({a,b}:Finset W9) := by
    by_contra! hn
    have hs : LeafSet g⊆({a,b}:Finset W9) := fun c hc=>hn c hc
    have hle := (Finset.card_le_card hs).trans Finset.card_le_two
    omega
  obtain ⟨c,hc,hcn⟩ := hex
  obtain ⟨d,hd⟩ := degree_one_has_leaf (Finset.mem_filter.mp hc).2
  have hne : s(a,b)≠s(c,d) := by
    intro he
    have hm : c∈s(a,b) := he ▸ Sym2.mem_mk_left c d
    have hh : c∈({a,b}:Finset W9) := by simpa [Sym2.mem_iff] using hm
    exact hcn hh
  exact ⟨a,b,c,d,hb,hd,hne⟩

/-- If exactly two deletion tests have unique matching, then the forced
edge union is exact, there is no leaf, exactly 12 edges, all forced sets
are pairwise disjoint, and degree sum is 24. Hamilton/chord analysis is
a separate outstanding proof obligation. -/
theorem exact_two_unique_profile {g : Graph 9} {ms : Test→W9→W9}
    (hm : ∀ i,Matching g (fixed9 i) (ms i)) (hmin : MinimalT g fixed9)
    (hh : 5≤(High9 g).card) (h2 : (uniqueSet g ms).card=2) :
    (∀ v : W9,2≤degree g v) ∧ (decode g).edgeFinset.card=12 ∧
      (∑ v : W9,degree g v)=24 ∧
      (∀ i j : Test,i≠j→Disjoint (forceEdges g ms i) (forceEdges g ms j)) := by
  have hcover := force_edges_native_exact hmin hm
  have hcount := incidence_exact (forceEdges g ms)
  rw [←hcover] at hcount
  have hsum := sum_forced_le g ms hm
  rw [h2] at hsum
  have hdegree := degree_sum_eq_edges g
  have hp := degree_pos_fixed9 hm
  have hlow := high_degree_sum_lower9 g 1 (by decide) hp
  have he : 10≤(decode g).edgeFinset.card := by omega
  have hleaves : ∀ v : W9,2≤degree g v := by
    intro v
    by_contra hn
    have hd : degree g v=1 := by have hl:=hp v;omega
    obtain ⟨w,hw⟩ := degree_one_has_leaf hd
    have hm3 := leaf_forced_multiplicity hm hw
    have hdup := overlap_ge_one_edge (forceEdges g ms) s(v,w) (by omega)
    have hE10 : (decode g).edgeFinset.card≤10 := by omega
    have hleafLow := degree_sum_leaf_lower g hp
    rw [hdegree] at hleafLow
    have h3 : 3≤(LeafSet g).card := by omega
    obtain ⟨a,b,c,d,hab,hcd,hne⟩ := three_leaves_two_incident_edges h3
    have ha := leaf_forced_multiplicity hm hab
    have hc := leaf_forced_multiplicity hm hcd
    have hdup2 := overlap_ge_two_edges (forceEdges g ms) hne (by omega) (by omega)
    omega
  have hlower := high_degree_sum_lower9 g 2 (by decide) hleaves
  have he12 : (decode g).edgeFinset.card=12 := by omega
  have hzero : overlap (forceEdges g ms)=0 := by omega
  refine ⟨hleaves,he12,by rw [hdegree,he12],?_⟩
  intro i j hne
  rw [Finset.disjoint_left]
  intro e hi hj
  have hm2 : 2≤multiplicity (forceEdges g ms) e := by
    have hh : i∈Finset.univ.filter (fun k=>e∈forceEdges g ms k) ∧
        j∈Finset.univ.filter (fun k=>e∈forceEdges g ms k) := by simp [hi,hj]
    exact Finset.one_lt_card.mpr ⟨i,hh.1,j,hh.2,hne⟩
  have hdup := overlap_ge_one_edge (forceEdges g ms) e (by omega)
  omega

#print axioms incidence_exact
#print axioms leaf_forced_multiplicity
#print axioms degree_sum_leaf_lower
#print axioms exact_two_unique_profile
end
end LovaszMin.FourNineThreeUniqueCount
