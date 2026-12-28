import LovaszFourNineControls
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/- UNCOMPILED candidate: stronger necessary normalization for a hypothetical
bad graph on nine vertices with the four fixed singleton roots. No new
graph enumeration or solver. Core involution lower-half/disagreement
arguments below specialize the already verified seven-vertex selection
proof to n=9; they are not new mathematical novelty. Native Mathlib
handshaking and Sym2 edge sets are used for the new counting step. -/
namespace LovaszMin.FourNineUnique
open FourNineReduction FourNineCNF
open scoped BigOperators
open Classical
noncomputable section
abbrev W := W9

theorem forced_orientation {g : Graph 9} {r a b : W}
    (h : ¬Perfect (removeEdge g a b) (some r))
    {m : W→W} (hm : Matching g (some r) m) : m a=b := by
  by_contra hno
  have hno' : m b≠a := by
    intro he
    have hi := BasisCatalog.mate_involution hm b
    rw [he] at hi
    exact hno hi
  exact h ⟨m,matching_survives hm hno hno'⟩

/-- The ordered half of a finite fixed-point-free involution
partitions its closed domain. Reuses the same exact finite
bijection as LovaszBasisPath.closed_involution_even, retaining
the particular lower-half cardinality needed for forcing counts. -/
theorem closed_lower_half (S : Finset W) (m : W→W)
    (hi : ∀ x,m (m x)=x) (hc : ∀ x∈S,m x∈S) (hn : ∀ x∈S,m x≠x) :
    S.card=2*(S.filter (fun x=>x<m x)).card := by
  let L := S.filter (fun x=>x<m x)
  let R := S.filter (fun x=>m x<x)
  have he : L.image m=R := by
    ext x
    constructor
    · intro hx
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hs,hlt⟩ := Finset.mem_filter.mp hy
      exact Finset.mem_filter.mpr ⟨hc y hs,by simpa [hi] using hlt⟩
    · intro hx
      obtain ⟨hs,hlt⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_image.mpr ⟨m x,Finset.mem_filter.mpr
        ⟨hc x hs,by simpa [hi] using hlt⟩,hi x⟩
  have hcard : R.card=L.card := by
    rw [←he,Finset.card_image_of_injective _ (Function.Involutive.injective hi)]
  have hd : Disjoint L R := by
    rw [Finset.disjoint_left]
    intro x hx hy
    exact lt_asymm (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
  have hu : L∪R=S := by
    ext x
    simp only [L,R,Finset.mem_union,Finset.mem_filter]
    constructor
    · rintro (h|h) <;> exact h.1
    · intro hx
      rcases lt_or_gt_of_ne (hn x hx).symm with h|h
      · exact Or.inl ⟨hx,h⟩
      · exact Or.inr ⟨hx,h⟩
  have hsum := congrArg Finset.card hu
  rw [Finset.card_union_of_disjoint hd,hcard] at hsum
  change S.card=2*L.card
  omega

def Lows (m : W→W) : Finset W := Finset.univ.filter (fun v=>v<m v)

theorem matching_lows_four {g : Graph 9} {r : W} {m : W→W}
    (hm : Matching g (some r) m) : (Lows m).card=4 := by
  let S := Finset.univ.erase r
  have hi := BasisCatalog.mate_involution hm
  have hc (v : W) (hv : v∈S) : m v∈S := by
    have hh := Finset.mem_erase.mp hv
    exact Finset.mem_erase.mpr ⟨(fun h=>(hm.2 v (fun he=>hh.1 (Option.some.inj he).symm)).1 (congrArg some h.symm)),
      Finset.mem_univ _⟩
  have hn (v : W) (hv : v∈S) : m v≠v :=
    matching_noFixed hm (fun he=>(Finset.mem_erase.mp hv).1 (Option.some.inj he).symm)
  have h := closed_lower_half S m hi hc hn
  have he : S.filter (fun x=>x<m x)=Lows m := by
    ext x
    simp only [Lows,S,Finset.mem_filter,Finset.mem_erase,Finset.mem_univ,true_and,and_true]
    constructor
    · exact fun h=>h.2
    · intro h
      refine ⟨?_,h⟩
      intro hh
      have hfix := hm.1 x (congrArg some hh.symm)
      rw [hfix] at h
      exact (lt_irrefl _) h
  rw [he] at h
  have hS : S.card=8 := by simp [S,Finset.card_erase_of_mem (Finset.mem_univ r)]
  omega

/-- Two unequal near-perfect matchings on the same nine labels must
disagree on at least four retained vertices.  Explicitly use three
distinct vertices x,m x,n x and the fourth m(n x). No matching census. -/
theorem disagreement_four {g : Graph 9} {r : W} {m n : W→W}
    (hm : Matching g (some r) m) (hn : Matching g (some r) n) (hne : m≠n) :
    4≤(Finset.univ.filter (fun v=>m v≠n v)).card := by
  classical
  obtain ⟨x,hx⟩ : ∃ x,m x≠n x := by
    by_contra h
    push_neg at h
    exact hne (funext h)
  let y := m x
  let z := n x
  let w := m z
  have hi := BasisCatalog.mate_involution hm
  have hj := BasisCatalog.mate_involution hn
  have hr : x≠r := by
    intro he
    subst x
    exact hx ((hm.1 _ rfl).trans (hn.1 _ rfl).symm)
  have xny : x≠y := (matching_noFixed hm (fun h=>hr (Option.some.inj h).symm)).symm
  have xnz : x≠z := (matching_noFixed hn (fun h=>hr (Option.some.inj h).symm)).symm
  have ynz : y≠z := hx
  have zne : z≠r := fun he=>(hn.2 x (fun h=>hr (Option.some.inj h).symm)).1 (congrArg some he.symm)
  have znw : z≠w := (matching_noFixed hm (fun h=>zne (Option.some.inj h).symm)).symm
  have xnw : x≠w := by
    intro he
    have hh := congrArg m he
    change m x=m (m z) at hh
    rw [hi] at hh
    exact ynz hh
  have ynw : y≠w := by
    intro he
    have hh := congrArg m he
    change m (m x)=m (m z) at hh
    rw [hi,hi] at hh
    exact xnz hh
  have closed (v : W) (hv : m v≠n v) : m (m v)≠n (m v) := by
    intro he
    rw [hi] at he
    have hh := congrArg n he
    rw [hj] at hh
    exact hv hh.symm
  have hy : m y≠n y := closed x hx
  have hz : m z≠n z := by
    intro he
    have hh : m z=x := by simpa [z,hj] using he
    have hhh := congrArg m hh
    rw [hi] at hhh
    exact ynz hhh.symm
  have hw : m w≠n w := closed z hz
  let S : Finset W := ({x,y,z,w} : Finset W)
  have hs : S ⊆ Finset.univ.filter (fun v=>m v≠n v) := by
    intro v hv
    have h : v=x ∨ v=y ∨ v=z ∨ v=w := by simpa [S] using hv
    rcases h with rfl|rfl|rfl|rfl <;> simp [hx,hy,hz,hw]
  have hcard : S.card=4 := by simp [S,xny,xnz,xnw,ynz,ynw,znw]
  have h := Finset.card_le_card hs
  omega

theorem common_lows_at_most_two {g : Graph 9} {r : W} {m n : W→W}
    (hm : Matching g (some r) m) (hn : Matching g (some r) n) (hne : m≠n) :
    (Finset.univ.filter (fun v=>v<m v ∧ m v=n v)).card≤2 := by
  classical
  let D := Finset.univ.filter (fun v=>m v≠n v)
  let S := Finset.univ.filter (fun v=>v≠r ∧ m v=n v)
  have hD := disagreement_four hm hn hne
  have hsub : S ⊆ Dᶜ := by
    intro v hv
    apply Finset.mem_compl.mpr
    intro hh
    exact (Finset.mem_filter.mp hh).2 (Finset.mem_filter.mp hv).2.2
  have hcard := Finset.card_le_card hsub
  have hsum := Finset.card_add_card_compl D
  simp only [Fintype.card_fin] at hsum
  have hi := BasisCatalog.mate_involution hm
  have hj := BasisCatalog.mate_involution hn
  have hc (v : W) (hv : v∈S) : m v∈S := by
    rcases (Finset.mem_filter.mp hv).2 with ⟨hv',he⟩
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_,?_⟩
    · intro h
      exact (hm.2 v (fun x=>hv' (Option.some.inj x).symm)).1 (congrArg some h.symm)
    · rw [hi,he,hj]
  have hn' (v : W) (hv : v∈S) : m v≠v :=
    matching_noFixed hm (fun he=>(Finset.mem_filter.mp hv).2.1 (Option.some.inj he).symm)
  have h := closed_lower_half S m hi hc hn'
  have he : S.filter (fun x=>x<m x) =
      Finset.univ.filter (fun v=>v<m v ∧ m v=n v) := by
    ext v
    simp only [S,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨⟨_,h⟩,hh⟩
      exact ⟨hh,h⟩
    · rintro ⟨hh,h⟩
      refine ⟨⟨?_,h⟩,hh⟩
      intro he
      have hfix := hm.1 v (congrArg some he.symm)
      rw [hfix] at hh
      exact (lt_irrefl _) hh
  rw [he] at h
  change 4≤D.card at hD
  omega

/-- Count only *forced* edges of a specified original deletion.
These are lower endpoints of its selected matching; no possible
matching or graph is enumerated. -/
def ForcedLows (g : Graph 9) (r : W) (m : W→W) : Finset W :=
  Finset.univ.filter (fun u=>u<m u ∧ ¬Perfect (removeEdge g u (m u)) (some r))

theorem forced_lows_le_four {g : Graph 9} {r : W} {m : W→W}
    (hm : Matching g (some r) m) : (ForcedLows g r m).card≤4 := by
  have hsub : ForcedLows g r m ⊆ Lows m := by
    intro u hu
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hu).2.1⟩
  have hc := Finset.card_le_card hsub
  rwa [matching_lows_four hm] at hc

theorem forced_lows_le_two {g : Graph 9} {r : W} {m n : W→W}
    (hm : Matching g (some r) m) (hn : Matching g (some r) n) (hne : m≠n) :
    (ForcedLows g r m).card≤2 := by
  have hsub : ForcedLows g r m ⊆ Finset.univ.filter (fun u=>u<m u ∧ m u=n u) := by
    intro u hu
    rcases (Finset.mem_filter.mp hu).2 with ⟨hlt,hforce⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hlt,(forced_orientation hforce hn).symm⟩
  exact (Finset.card_le_card hsub).trans (common_lows_at_most_two hm hn hne)


/-- Actual unordered edges forced by each deletion, using the chosen
matching only as an enumeration of forced edges; no synthetic graph. -/
def forceEdges (g : Graph 9) (ms : Test→W→W) (i : Test) : Finset (Sym2 W) :=
  (ForcedLows g (root9 i) (ms i)).image (fun a => s(a,ms i a))

def fourUnion {α : Type*} [DecidableEq α] (F : Test→Finset α) : Finset α :=
  F 0 ∪ F 1 ∪ F 2 ∪ F 3

theorem mem_fourUnion {α : Type*} [DecidableEq α] (F : Test→Finset α) (x : α) :
    x∈fourUnion F ↔ ∃ i : Test,x∈F i := by
  simp only [fourUnion,Finset.mem_union]
  constructor
  · rintro (((h|h)|h)|h)
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩
    · exact ⟨3,h⟩
  · rintro ⟨i,hi⟩
    revert i
    apply fin4Cases <;> intro h <;> tauto

theorem fourUnion_card_le {α : Type*} [DecidableEq α] (F : Test→Finset α) :
    (fourUnion F).card≤∑ i : Test,(F i).card := by
  have h01 := Finset.card_union_add_card_inter (F 0) (F 1)
  have h012 := Finset.card_union_add_card_inter (F 0∪F 1) (F 2)
  have h0123 := Finset.card_union_add_card_inter (F 0∪F 1∪F 2) (F 3)
  simp [fourUnion,Fin.sum_univ_succ]
  simp only [Finset.union_assoc] at h01 h012 h0123
  omega

/-- If one edge is counted by two different deletion tests, the union
has strictly smaller cardinality than the sum. Erase just one of the
duplicate memberships (without changing the union). -/
theorem fourUnion_card_lt_of_overlap {α : Type*} [DecidableEq α]
    (F : Test→Finset α) {i j : Test} {x : α}
    (hne : i≠j) (hi : x∈F i) (hj : x∈F j) :
    (fourUnion F).card<∑ k : Test,(F k).card := by
  let F' : Test→Finset α := fun k => if k=i then (F k).erase x else F k
  have hEq : fourUnion F=fourUnion F' := by
    ext y
    rw [mem_fourUnion,mem_fourUnion]
    constructor
    · rintro ⟨k,hy⟩
      by_cases hk : k=i
      · subst k
        by_cases h : y=x
        · subst y
          exact ⟨j,by simpa [F',hne.symm] using hj⟩
        · exact ⟨i,by simpa [F',h] using hy⟩
      · exact ⟨k,by simpa [F',hk] using hy⟩
    · rintro ⟨k,hy⟩
      exact ⟨k,by
        by_cases hk : k=i
        · exact Finset.mem_of_mem_erase (by simpa [F',hk] using hy)
        · simpa [F',hk] using hy⟩
  have hlt : (∑ k : Test,(F' k).card)<∑ k : Test,(F k).card := by
    apply Finset.sum_lt_sum
    · intro k _
      by_cases hk : k=i
      · simpa [F',hk] using (Finset.card_le_card (Finset.erase_subset x (F i)))
      · simp [F',hk]
    · exact ⟨i,Finset.mem_univ _,by
        rw [show F' i=(F i).erase x by simp [F']]
        rw [Finset.card_erase_of_mem hi]
        have hp := Finset.card_pos.mpr ⟨x,hi⟩
        omega⟩
  rw [hEq]
  exact (fourUnion_card_le F').trans_lt hlt

theorem forced_edge_mem {g : Graph 9} {ms : Test→W→W} {i : Test}
    (hm : Matching g (fixed9 i) (ms i)) {a b : W} (hab : a<b)
    (hf : ¬Perfect (removeEdge g a b) (fixed9 i)) :
    s(a,b)∈forceEdges g ms i := by
  have hmate := forced_orientation hf hm
  have hl : a∈ForcedLows g (root9 i) (ms i) := by
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _,by simpa [hmate] using hab,by simpa [hmate,fixed9] using hf⟩
  exact Finset.mem_image.mpr ⟨a,hl,by rw [hmate]⟩

/-- The edge-minimality obligation gives actual coverage by forced edges. -/
theorem native_edges_covered {g : Graph 9} {ms : Test→W→W}
    (hmin : MinimalT g fixed9) (hm : ∀ i,Matching g (fixed9 i) (ms i)) :
    (decode g).edgeFinset⊆fourUnion (forceEdges g ms) := by
  intro e he
  obtain ⟨a,b⟩ := e
  have ha : g.adj a b=true := SimpleGraph.mem_edgeFinset.mp he
  have hn := BasisCatalog.adj_ne ha
  rw [mem_fourUnion]
  rcases lt_or_gt_of_ne hn with hlt|hlt
  · obtain ⟨i,hi⟩ := hmin a b ha
    exact ⟨i,forced_edge_mem (hm i) hlt hi⟩
  · obtain ⟨i,hi⟩ := hmin b a (by rwa [g.symm])
    refine ⟨i,?_⟩
    change s(a,b)∈forceEdges g ms i
    rw [Sym2.eq_swap]
    exact forced_edge_mem (hm i) hlt hi

theorem degree_decode9 (g : Graph 9) (v : W) :
    degree g v=(decode g).degree v := by
  have h := degree_transport (Equiv.refl W) (decode g) v
  simpa [encode_decode,nativeDegree_eq_mathlib] using h

theorem degree_sum_eq_edges (g : Graph 9) :
    (∑ v : W,degree g v)=2*(decode g).edgeFinset.card := by
  simp_rw [degree_decode9]
  exact (decode g).sum_degrees_eq_twice_card_edges

def UniqueRoot (g : Graph 9) (ms : Test→W→W) (i : Test) : Prop :=
  ∀ m,Matching g (fixed9 i) m→m=ms i

def uniqueSet (g : Graph 9) (ms : Test→W→W) : Finset Test :=
  Finset.univ.filter (UniqueRoot g ms)

theorem sum_forced_le (g : Graph 9) (ms : Test→W→W)
    (hm : ∀ i,Matching g (fixed9 i) (ms i)) :
    (∑ i : Test,(forceEdges g ms i).card)≤8+2*(uniqueSet g ms).card := by
  have h : (∑ i : Test,(forceEdges g ms i).card)≤
      ∑ i : Test, (2+2*(if UniqueRoot g ms i then 1 else 0)) := by
    apply Finset.sum_le_sum
    intro i _
    have hcard : (forceEdges g ms i).card≤(ForcedLows g (root9 i) (ms i)).card :=
      Finset.card_image_le
    by_cases hi : UniqueRoot g ms i
    · simpa [hi] using hcard.trans (forced_lows_le_four (hm i))
    · have hx : ∃ m,Matching g (fixed9 i) m ∧ m≠ms i := by
        by_contra! hn
        exact hi hn
      obtain ⟨m,hM,hneq⟩ := hx
      simpa [hi] using hcard.trans (forced_lows_le_two (hm i) hM hneq.symm)
  rw [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_boole] at h
  simpa [uniqueSet] using h

theorem degree_pos_fixed9 {g : Graph 9} {ms : Test→W→W}
    (hm : ∀ i,Matching g (fixed9 i) (ms i)) (v : W) : 1≤degree g v := by
  have hn : ∃ i : Test,root9 i≠v := by
    by_cases h : v=root9 0
    · exact ⟨1,fun he=>(by decide : (1:Test)≠0) (root9_injective (he.trans h))⟩
    · exact ⟨0,fun he=>h he.symm⟩
  obtain ⟨i,hi⟩ := hn
  have hj := (hm i).2 v (fun he=>hi (Option.some.inj he))
  rw [FourSmall.degree_eq_filter_card]
  exact Finset.card_pos.mpr ⟨ms i v,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj.2.2⟩⟩

theorem high_degree_sum_lower9 (g : Graph 9) (b : Nat) (hb : b≤3)
    (hp : ∀ v : W,b≤degree g v) :
    9*b+(3-b)*(High9 g).card≤∑ v : W,degree g v := by
  have h : (∑ v : W, (b+(3-b)*(if 3≤degree g v then 1 else 0)))≤
      ∑ v : W,degree g v := by
    apply Finset.sum_le_sum
    intro v _
    by_cases h' : 3≤degree g v
    · simp only [h',if_true,mul_one]; omega
    · simpa [h'] using hp v
  rw [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_boole] at h
  simpa [High9,Nat.mul_comm] using h

theorem degree_one_has_leaf {g : Graph 9} {v : W} (hd : degree g v=1) :
    ∃ w : W,BasisCatalog.Leaf g v w := by
  rw [FourSmall.degree_eq_filter_card] at hd
  obtain ⟨w,hw⟩ := Finset.card_eq_one.mp hd
  refine ⟨w,?_⟩
  intro z
  have h : z∈(Finset.univ.filter fun x : W=>g.adj v x=true)↔z=w := by
    rw [hw,Finset.mem_singleton]
  simpa using h

/-- A leaf forces its incident edge in every test NOT deleting the leaf.
The orientation may be reversed; the deletion's matching still requires
the incident edge. -/
theorem leaf_forces_both_orientations {g : Graph 9} {v w r : W}
    (h : BasisCatalog.Leaf g v w) (hr : r≠v) :
    (¬Perfect (removeEdge g v w) (some r)) ∧
    (¬Perfect (removeEdge g w v) (some r)) := by
  constructor <;>
    rintro ⟨m,hm⟩ <;>
    have hM := matching_remove_original hm <;>
    have he := (hm.2 v (fun he=>hr (Option.some.inj he))).2.2 <;>
    have hmate := (h (m v)).mp ((hM.2 v (fun he=>hr (Option.some.inj he))).2.2) <;>
    simp [removeEdge,hmate] at he

theorem two_tests_retain_leaf (v : W) :
    ∃ i j : Test,i≠j ∧ root9 i≠v ∧ root9 j≠v := by
  by_cases h0 : root9 0=v
  · exact ⟨1,2,by decide,
      fun h=>(by decide : (1:Test)≠0) (root9_injective (h.trans h0.symm)),
      fun h=>(by decide : (2:Test)≠0) (root9_injective (h.trans h0.symm))⟩
  · by_cases h1 : root9 1=v
    · exact ⟨0,2,by decide,h0,
        fun h=>(by decide : (2:Test)≠1) (root9_injective (h.trans h1.symm))⟩
    · exact ⟨0,1,by decide,h0,h1⟩

theorem leaf_implies_overlap {g : Graph 9} {ms : Test→W→W}
    (hm : ∀ i,Matching g (fixed9 i) (ms i)) {v w : W}
    (h : BasisCatalog.Leaf g v w) :
    ∃ i j : Test,i≠j ∧ s(v,w)∈forceEdges g ms i ∧ s(v,w)∈forceEdges g ms j := by
  have hn := BasisCatalog.adj_ne ((h w).mpr rfl)
  have hmem (i : Test) (hi : root9 i≠v) : s(v,w)∈forceEdges g ms i := by
    have hf := leaf_forces_both_orientations h hi
    rcases lt_or_gt_of_ne hn with hlt|hlt
    · exact forced_edge_mem (hm i) hlt hf.1
    · rw [Sym2.eq_swap]
      exact forced_edge_mem (hm i) hlt hf.2
  obtain ⟨i,j,hij,hi,hj⟩ := two_tests_retain_leaf v
  exact ⟨i,j,hij,hmem i hi,hmem j hj⟩

/-- Stronger n9 mathematical cut. A counterexample with at most one
unique root could have at most ten forced-edge incidences. Five
high vertices require at least ten distinct edges. Such a graph must
have a leaf, duplicating a forced edge between two tests, contradiction.
This proof needs no bipartiteness or solver result. -/
theorem at_least_two_unique9_fixed {g : Graph 9} {ms : Test→W→W}
    (hm : ∀ i,Matching g (fixed9 i) (ms i)) (hmin : MinimalT g fixed9)
    (hh : 5≤(High9 g).card) : 2≤(uniqueSet g ms).card := by
  by_contra hn
  have hsum := sum_forced_le g ms hm
  have hcover := Finset.card_le_card (native_edges_covered hmin hm)
  have hU := fourUnion_card_le (forceEdges g ms)
  have hdegree := degree_sum_eq_edges g
  have hp := degree_pos_fixed9 hm
  have hlow := high_degree_sum_lower9 g 1 (by decide) hp
  have he : 10≤(decode g).edgeFinset.card := by omega
  have hleaf : ∃ v : W,degree g v=1 := by
    by_contra! hnone
    have h2 (v : W) : 2≤degree g v := by have h:=hp v; have hn:=hnone v; omega
    have hlow2 := high_degree_sum_lower9 g 2 (by decide) h2
    omega
  obtain ⟨v,hv⟩ := hleaf
  obtain ⟨w,hw⟩ := degree_one_has_leaf hv
  obtain ⟨i,j,hij,hi,hj⟩ := leaf_implies_overlap hm hw
  have hstrict := fourUnion_card_lt_of_overlap (forceEdges g ms) hij hi hj
  omega

/-- Original input (including empty/repeated Option labels) admits
a genuine fixed-root representative with two distinct unique deletion
tests. This is a necessary mathematical cut, NOT n9 exclusion. -/
theorem original_bad9_to_two_unique (g : Graph 9) (ds : Test→Option W)
    (ha : AdmissibleT g ds) (hmin : MinimalT g ds) (hh : 5≤(High9 g).card) :
    ∃ G : Graph 9, AdmissibleT G fixed9 ∧ MinimalT G fixed9 ∧
      5≤(High9 G).card ∧ ∃ ms : Test→W→W,
      (∀ i,Matching G (fixed9 i) (ms i)) ∧
      ∃ i j : Test,i≠j ∧ UniqueRoot G ms i ∧ UniqueRoot G ms j := by
  obtain ⟨G,ha',hm',hh'⟩ := original_bad9_to_fixed g ds ha hmin hh
  let ms := fun i=>Classical.choose (ha' i)
  have hs : ∀ i,Matching G (fixed9 i) (ms i) := fun i=>Classical.choose_spec (ha' i)
  have h2 := at_least_two_unique9_fixed hs hm' hh'
  obtain ⟨i,hi,j,hj,hij⟩ := Finset.one_lt_card.mp (show 1<(uniqueSet G ms).card by omega)
  exact ⟨G,ha',hm',hh',ms,hs,i,j,hij,(Finset.mem_filter.mp hi).2,(Finset.mem_filter.mp hj).2⟩

#print axioms sum_forced_le
#print axioms leaf_implies_overlap
#print axioms at_least_two_unique9_fixed
#print axioms original_bad9_to_two_unique
end
end LovaszMin.FourNineUnique
