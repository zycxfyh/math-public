import LovaszFourSevenCount
import Mathlib.Algebra.BigOperators.Fin

/- Global reduction of an arbitrary seven-vertex four-test
edge-minimal counterexample. Empty/repeated deletion tests are
explicitly handled.  It selects a high deleted vertex with UNIQUE
base near-perfect matching. No finite graph or matching enumeration;
only finite cardinal arithmetic and partner involutions. Candidate. -/
namespace LovaszMin.FourSevenSelection
open FourSevenPaths FourSevenFlip FourSevenSemantics FourSevenNormalized FourSevenCount
open scoped BigOperators
open Classical
noncomputable section

def High (g : Graph 7) : Finset W := Finset.univ.filter (fun v=>3≤degree g v)
def RootSet (q : Fin 4→W) : Finset W := Finset.univ.image q

theorem singleton_tests {g : Graph 7} {ds : Fin 4→Option W}
    (ha : AdmissibleT g ds) : ∃ q : Fin 4→W, ∀ i,ds i=some (q i) := by
  have hex (i : Fin 4) : ∃ r : W, ds i=some r := by
    cases h : ds i with
    | none =>
      have hp : Perfect g none := h ▸ ha i
      have hh := matching_none_even hp
      omega
    | some r => exact ⟨r,rfl⟩
  exact ⟨fun i=>Classical.choose (hex i),fun i=>Classical.choose_spec (hex i)⟩

/-- Choose the SAME matching whenever deletion vertices coincide. -/
def canonical (g : Graph 7) (r : W) : W→W :=
  if h : Perfect g (some r) then Classical.choose h else id

theorem canonical_matching {g : Graph 7} {r : W}
    (h : Perfect g (some r)) : Matching g (some r) (canonical g r) := by
  unfold canonical
  rw [dif_pos h]
  exact Classical.choose_spec h

theorem degree_le_rootset {g : Graph 7} {q : Fin 4→W}
    (ha : ∀ i,Perfect g (some (q i))) (hm : MinimalT g (some∘q))
    (v : W) : degree g v≤(RootSet q).card := by
  classical
  let ms := fun i=>canonical g (q i)
  have hms : ∀ i, Matching g ((some∘q) i) (ms i) :=
    fun i=>canonical_matching (ha i)
  rw [FourSmall.degree_eq_filter_card]
  have hS : Finset.univ.filter (fun b=>g.adj v b=true) ⊆
      (RootSet q).image (fun r=>canonical g r v) := by
    intro b hb
    obtain ⟨i,hi⟩ := matched_partner_coverT hm ms hms v b (Finset.mem_filter.mp hb).2
    exact Finset.mem_image.mpr ⟨q i,Finset.mem_image.mpr ⟨i,Finset.mem_univ i,rfl⟩,hi⟩
  exact (Finset.card_le_card hS).trans Finset.card_image_le

theorem root_degree_le_rootset_pred {g : Graph 7} {q : Fin 4→W}
    (ha : ∀ i,Perfect g (some (q i))) (hm : MinimalT g (some∘q))
    (v : W) (hv : v∈RootSet q) : degree g v≤(RootSet q).card-1 := by
  classical
  let ms := fun i=>canonical g (q i)
  have hms : ∀ i, Matching g ((some∘q) i) (ms i) :=
    fun i=>canonical_matching (ha i)
  rw [FourSmall.degree_eq_filter_card]
  have hS : Finset.univ.filter (fun b=>g.adj v b=true) ⊆
      ((RootSet q).erase v).image (fun r=>canonical g r v) := by
    intro b hb
    have hadj := (Finset.mem_filter.mp hb).2
    obtain ⟨i,hi⟩ := matched_partner_coverT hm ms hms v b hadj
    have hne : q i≠v := by
      intro he
      have hk := (hms i).1 v (congrArg some he)
      rw [hk] at hi
      rw [←hi,g.loopless] at hadj
      contradiction
    exact Finset.mem_image.mpr ⟨q i,Finset.mem_erase.mpr
      ⟨hne,Finset.mem_image.mpr ⟨i,Finset.mem_univ i,rfl⟩⟩,hi⟩
  have h := (Finset.card_le_card hS).trans Finset.card_image_le
  rwa [Finset.card_erase_of_mem hv] at h

theorem rootset_card_lt_of_repeat {q : Fin 4→W} {i j : Fin 4}
    (hne : i≠j) (he : q i=q j) : (RootSet q).card≤3 := by
  classical
  have hs : RootSet q = (Finset.univ.erase i).image q := by
    ext v
    constructor
    · intro hv
      obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hv
      by_cases h : k=i
      · subst k
        exact Finset.mem_image.mpr ⟨j,Finset.mem_erase.mpr ⟨hne.symm,Finset.mem_univ j⟩,he.symm⟩
      · exact Finset.mem_image.mpr ⟨k,Finset.mem_erase.mpr ⟨h,Finset.mem_univ k⟩,rfl⟩
    · intro hv
      obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hv
      exact Finset.mem_image.mpr ⟨k,Finset.mem_univ k,rfl⟩
  rw [hs]
  have h := Finset.card_image_le (s:=Finset.univ.erase i) (f:=q)
  simpa [Finset.card_erase_of_mem (Finset.mem_univ i)] using h

/-- Five or more high-degree vertices force all four distinct roots.
The proof remains valid when deletion sets in the original statement
repeat; no artificial distinctness assumption is introduced. -/
theorem roots_injective_of_many_high {g : Graph 7} {q : Fin 4→W}
    (ha : ∀ i,Perfect g (some (q i))) (hm : MinimalT g (some∘q))
    (hh : 5≤(High g).card) : Function.Injective q := by
  classical
  intro i j he
  by_contra hn
  have hR := rootset_card_lt_of_repeat hn he
  have hmany : 3≤(RootSet q).card := by
    obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0<(High g).card by omega)
    have hdeg := (Finset.mem_filter.mp hv).2
    exact hdeg.trans (degree_le_rootset ha hm v)
  have hs : High g ⊆ (RootSet q)ᶜ := by
    intro v hv
    apply Finset.mem_compl.mpr
    intro hv'
    have hdeg := (Finset.mem_filter.mp hv).2
    have hlow := root_degree_le_rootset_pred ha hm v hv'
    omega
  have hc := Finset.card_le_card hs
  have hsum := Finset.card_add_card_compl (RootSet q)
  simp only [Fintype.card_fin] at hsum
  omega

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

theorem matching_lows_three {g : Graph 7} {r : W} {m : W→W}
    (hm : Matching g (some r) m) : (Lows m).card=3 := by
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
  have hS : S.card=6 := by simp [S,Finset.card_erase_of_mem (Finset.mem_univ r)]
  omega

/-- Two unequal near-perfect matchings on the same seven labels must
disagree on at least four retained vertices.  Explicitly use three
distinct vertices x,m x,n x and the fourth m(n x). No matching census. -/
theorem disagreement_four {g : Graph 7} {r : W} {m n : W→W}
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

theorem common_lows_at_most_one {g : Graph 7} {r : W} {m n : W→W}
    (hm : Matching g (some r) m) (hn : Matching g (some r) n) (hne : m≠n) :
    (Finset.univ.filter (fun v=>v<m v ∧ m v=n v)).card≤1 := by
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
def ForcedLows (g : Graph 7) (r : W) (m : W→W) : Finset W :=
  Finset.univ.filter (fun u=>u<m u ∧ ¬Perfect (removeEdge g u (m u)) (some r))

theorem forced_lows_le_three {g : Graph 7} {r : W} {m : W→W}
    (hm : Matching g (some r) m) : (ForcedLows g r m).card≤3 := by
  have hsub : ForcedLows g r m ⊆ Lows m := by
    intro u hu
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hu).2.1⟩
  have hc := Finset.card_le_card hsub
  rwa [matching_lows_three hm] at hc

theorem forced_lows_le_one {g : Graph 7} {r : W} {m n : W→W}
    (hm : Matching g (some r) m) (hn : Matching g (some r) n) (hne : m≠n) :
    (ForcedLows g r m).card≤1 := by
  have hsub : ForcedLows g r m ⊆ Finset.univ.filter (fun u=>u<m u ∧ m u=n u) := by
    intro u hu
    rcases (Finset.mem_filter.mp hu).2 with ⟨hlt,hforce⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hlt,(forced_orientation hforce hn).symm⟩
  exact (Finset.card_le_card hsub).trans (common_lows_at_most_one hm hn hne)

def forceList (g : Graph 7) (q : Fin 4→W) (ms : Fin 4→W→W) (i : Fin 4) : List (W×W) :=
  (ForcedLows g (q i) (ms i)).toList.map (fun u=>(u,ms i u))
def forceCover (g : Graph 7) (q : Fin 4→W) (ms : Fin 4→W→W) : List (W×W) :=
  forceList g q ms 0 ++ forceList g q ms 1 ++ forceList g q ms 2 ++ forceList g q ms 3

theorem forceList_len (g : Graph 7) (q : Fin 4→W) (ms : Fin 4→W→W) (i : Fin 4) :
    (forceList g q ms i).length=(ForcedLows g (q i) (ms i)).card := by simp [forceList]

theorem forceCover_len (g : Graph 7) (q : Fin 4→W) (ms : Fin 4→W→W) :
    (forceCover g q ms).length=∑ i : Fin 4,(ForcedLows g (q i) (ms i)).card := by
  simp [forceCover,forceList_len,Fin.sum_univ_succ,Nat.add_assoc]

theorem forceList_mem {g : Graph 7} {q : Fin 4→W} {ms : Fin 4→W→W}
    (i : Fin 4) {u : W} (h : u∈ForcedLows g (q i) (ms i)) :
    (u,ms i u)∈forceCover g q ms := by
  have hmem : (u,ms i u)∈forceList g q ms i := List.mem_map.mpr ⟨u,by simpa using h,rfl⟩
  have aux : ∀ k : Fin 4, (u,ms k u)∈forceList g q ms k → (u,ms k u)∈forceCover g q ms := by
    apply fin4Cases <;> intro hh <;> simp [forceCover,hh]
  exact aux i hmem

theorem forced_cover_edges {g : Graph 7} {q : Fin 4→W} {ms : Fin 4→W→W}
    (hmin : MinimalT g (some∘q)) (hm : ∀ i,Matching g (some (q i)) (ms i))
    (u v : W) (he : g.adj u v=true) :
    (u,v)∈forceCover g q ms ∨ (v,u)∈forceCover g q ms := by
  have forward (a b : W) (hlt : a<b) (hab : g.adj a b=true) :
      (a,b)∈forceCover g q ms := by
    obtain ⟨i,hi⟩ := hmin a b hab
    have hmate := forced_orientation hi (hm i)
    have hl : a∈ForcedLows g (q i) (ms i) := by
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ _,by simpa [hmate] using hlt,by simpa [hmate] using hi⟩
    simpa [hmate] using forceList_mem i hl
  have hne : u≠v := by intro h;rw [h,g.loopless] at he; contradiction
  rcases lt_or_gt_of_ne hne with h|h
  · exact Or.inl (forward u v h he)
  · exact Or.inr (forward v u h (by rwa [g.symm]))

theorem positive_degrees_from_distinct {g : Graph 7} {q : Fin 4→W}
    (hq : Function.Injective q) {ms : Fin 4→W→W}
    (hm : ∀ i,Matching g (some (q i)) (ms i)) (v : W) : 1≤degree g v := by
  by_cases h : v=q 0
  · have h' : q 1≠v := by
      intro he
      have h10 : (1:Fin 4)=0 := hq (he.trans h)
      contradiction
    exact degree_pos_of_adj ((hm 1).2 v (fun he=>h' (Option.some.inj he))).2.2
  · exact degree_pos_of_adj ((hm 0).2 v (fun he=>h (Option.some.inj he).symm)).2.2

theorem two_nonunique_sum_bound : ∀ i j : Fin 4, i≠j →
    (∑ k : Fin 4, if k=i∨k=j then (1:Nat) else 3) = 8 := by decide +kernel

/-- If at least five vertices have high degree, no two deletions can
have alternative (nonunique) perfect matchings: they would account
for at most 1+1+3+3 forced edges, whereas the degree sum needs ≥17. -/
theorem two_nonunique_impossible {g : Graph 7} {q : Fin 4→W}
    (hq : Function.Injective q) (hmin : MinimalT g (some∘q))
    {ms : Fin 4→W→W} (hm : ∀ k,Matching g (some (q k)) (ms k))
    (hh : 5≤(High g).card)
    {i j : Fin 4} (hne : i≠j)
    {mi mj : W→W} (hmi : Matching g (some (q i)) mi) (hmj : Matching g (some (q j)) mj)
    (hi : ms i≠mi) (hj : ms j≠mj) : False := by
  have hs : (∑ k : Fin 4,(ForcedLows g (q k) (ms k)).card) ≤
      ∑ k : Fin 4, if k=i∨k=j then (1:Nat) else 3 := by
    apply Finset.sum_le_sum
    intro k _
    by_cases hk : k=i∨k=j
    · rcases hk with hki|hkj
      · subst k; simpa using forced_lows_le_one (hm i) hmi hi
      · subst k; simpa using forced_lows_le_one (hm j) hmj hj
    · simpa [hk] using forced_lows_le_three (hm k)
  have hb := two_nonunique_sum_bound i j hne
  have hlen := forceCover_len g q ms
  have hupper := total_degree_le_twice_length _ (forced_cover_edges hmin hm)
  have hlower := high_degree_sum_lower g (positive_degrees_from_distinct hq hm)
  change 5≤(Finset.univ.filter (fun v=>3≤degree g v)).card at hh
  omega

/-- From the original graph obtain some high root whose deletion
has a UNIQUE near-perfect matching. Only three unmarked vertices
remain, hence ≥5 high vertices imply at least two high roots. -/
theorem exists_high_unique_root {g : Graph 7} {q : Fin 4→W}
    (hq : Function.Injective q) (hmin : MinimalT g (some∘q))
    {ms : Fin 4→W→W} (hm : ∀ k,Matching g (some (q k)) (ms k))
    (hh : 5≤(High g).card) :
    ∃ i : Fin 4, 3≤degree g (q i) ∧
      ∀ m, Matching g (some (q i)) m→m=ms i := by
  classical
  have hcard : (RootSet q).card=4 := by
    rw [RootSet,Finset.card_image_of_injective _ hq]
    simp
  have hsum := Finset.card_union_add_card_inter (High g) (RootSet q)
  have hunion := Finset.card_le_univ (High g∪RootSet q)
  simp only [Fintype.card_fin] at hunion
  have hinter : 1<(High g∩RootSet q).card := by omega
  obtain ⟨u,hu,v,hv,huv⟩ := Finset.one_lt_card.mp hinter
  have hU := Finset.mem_inter.mp hu
  have hV := Finset.mem_inter.mp hv
  obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hU.2
  obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hV.2
  have hi' : 3≤degree g (q i) := by rw [hi];exact (Finset.mem_filter.mp hU.1).2
  have hj' : 3≤degree g (q j) := by rw [hj];exact (Finset.mem_filter.mp hV.1).2
  have hij : i≠j := fun he=>huv (hi.symm.trans ((congrArg q he).trans hj))
  by_cases huniq : ∀ m, Matching g (some (q i)) m→m=ms i
  · exact ⟨i,hi',huniq⟩
  · by_cases huniq' : ∀ m, Matching g (some (q j)) m→m=ms j
    · exact ⟨j,hj',huniq'⟩
    · push_neg at huniq huniq'
      obtain ⟨mi,hmi,hine⟩ := huniq
      obtain ⟨mj,hmj,hjne⟩ := huniq'
      exact False.elim (two_nonunique_impossible hq hmin hm hh hij hmi hmj hine.symm hjne.symm)

#print axioms singleton_tests
#print axioms roots_injective_of_many_high
#print axioms matching_lows_three
#print axioms disagreement_four
#print axioms common_lows_at_most_one
#print axioms forced_cover_edges
#print axioms two_nonunique_impossible
#print axioms exists_high_unique_root
end
end LovaszMin.FourSevenSelection
