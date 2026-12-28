import LovaszSevenStrongAudit
import LovaszFourNineThreeUniqueCount
namespace LovaszMin.ElevenCount
open Classical BasisCatalog FourSmallGeneral
open scoped BigOperators
open FourNineUnique (fourUnion mem_fourUnion fourUnion_card_le)
open FourNineThreeUniqueCount (multiplicity overlap incidence_exact)
noncomputable section
abbrev W := Fin 11
abbrev Test := Fin 4
variable {q : Test→W}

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

theorem matching_lows_five {g : Graph 11} {r : W} {m : W→W}
    (hm : Matching g (some r) m) : (Lows m).card=5 := by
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
  have hS : S.card=10 := by simp [S,Finset.card_erase_of_mem (Finset.mem_univ r)]
  omega


theorem common_lows_at_most_three {g : Graph 11} {r : W} {m n : W→W}
    (hm : Matching g (some r) m) (hn : Matching g (some r) n) (hne : m≠n) :
    (Finset.univ.filter (fun v=>v<m v ∧ m v=n v)).card≤3 := by
  classical
  let D := Finset.univ.filter (fun v=>m v≠n v)
  let S := Finset.univ.filter (fun v=>v≠r ∧ m v=n v)
  have hD := FourSmallGeneral.disagreement_four hm hn hne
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
def ForcedLows (g : Graph 11) (r : W) (m : W→W) : Finset W :=
  Finset.univ.filter (fun u=>u<m u ∧ ¬Perfect (removeEdge g u (m u)) (some r))

theorem forced_lows_le_five {g : Graph 11} {r : W} {m : W→W}
    (hm : Matching g (some r) m) : (ForcedLows g r m).card≤5 := by
  have hsub : ForcedLows g r m ⊆ Lows m := by
    intro u hu
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hu).2.1⟩
  have hc := Finset.card_le_card hsub
  rwa [matching_lows_five hm] at hc

theorem forced_lows_le_three {g : Graph 11} {r : W} {m n : W→W}
    (hm : Matching g (some r) m) (hn : Matching g (some r) n) (hne : m≠n) :
    (ForcedLows g r m).card≤3 := by
  have hsub : ForcedLows g r m ⊆ Finset.univ.filter (fun u=>u<m u ∧ m u=n u) := by
    intro u hu
    rcases (Finset.mem_filter.mp hu).2 with ⟨hlt,hforce⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hlt,(FourGenericPrune.forced_orientation hforce hn).symm⟩
  exact (Finset.card_le_card hsub).trans (common_lows_at_most_three hm hn hne)


/-- Actual unordered edges forced by each deletion, using the chosen
matching only as an enumeration of forced edges; no synthetic graph. -/
def forceEdges (g : Graph 11) (q : Test→W) (ms : Test→W→W) (i : Test) : Finset (Sym2 W) :=
  (ForcedLows g (q i) (ms i)).image (fun a => s(a,ms i a))


theorem forced_edge_mem {g : Graph 11} {ms : Test→W→W} {i : Test}
    (hm : Matching g (some (q i)) (ms i)) {a b : W} (hab : a<b)
    (hf : ¬Perfect (removeEdge g a b) (some (q i))) :
    s(a,b)∈forceEdges g q ms i := by
  have hmate := FourGenericPrune.forced_orientation hf hm
  have hl : a∈ForcedLows g (q i) (ms i) := by
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _,by simpa [hmate] using hab,by simpa [hmate] using hf⟩
  exact Finset.mem_image.mpr ⟨a,hl,by rw [hmate]⟩

/-- The edge-minimality obligation gives actual coverage by forced edges. -/
theorem native_edges_covered {g : Graph 11} {ms : Test→W→W}
    (hmin : MinimalT g (some∘q)) (hm : ∀ i,Matching g (some (q i)) (ms i)) :
    (decode g).edgeFinset⊆fourUnion (forceEdges g q ms) := by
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
    change s(a,b)∈forceEdges g q ms i
    rw [Sym2.eq_swap]
    exact forced_edge_mem (hm i) hlt hi


def UniqueRoot (g : Graph 11) (q : Test→W) (ms : Test→W→W) (i : Test) : Prop :=
  ∀ m,Matching g (some (q i)) m→m=ms i

def uniqueSet (g : Graph 11) (q : Test→W) (ms : Test→W→W) : Finset Test :=
  Finset.univ.filter (UniqueRoot g q ms)

theorem sum_forced_le (g : Graph 11) (q : Test→W) (ms : Test→W→W)
    (hm : ∀ i,Matching g (some (q i)) (ms i)) :
    (∑ i : Test,(forceEdges g q ms i).card)≤12+2*(uniqueSet g q ms).card := by
  have h : (∑ i : Test,(forceEdges g q ms i).card)≤
      ∑ i : Test, (3+2*(if UniqueRoot g q ms i then 1 else 0)) := by
    apply Finset.sum_le_sum
    intro i _
    have hcard : (forceEdges g q ms i).card≤(ForcedLows g (q i) (ms i)).card :=
      Finset.card_image_le
    by_cases hi : UniqueRoot g q ms i
    · simpa [hi] using hcard.trans (forced_lows_le_five (hm i))
    · have hx : ∃ m,Matching g (some (q i)) m ∧ m≠ms i := by
        by_contra! hn
        exact hi hn
      obtain ⟨m,hM,hneq⟩ := hx
      simpa [hi] using hcard.trans (forced_lows_le_three (hm i) hM hneq.symm)
  rw [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_boole] at h
  simpa [uniqueSet] using h


theorem high_degree_sum_lower (g : Graph 11) (b : Nat) (hb : b≤3)
    (hp : ∀ v : W,b≤degree g v) :
    11*b+(3-b)*(High g).card≤∑ v : W,degree g v := by
  have h : (∑ v : W, (b+(3-b)*(if 3≤degree g v then 1 else 0)))≤
      ∑ v : W,degree g v := by
    apply Finset.sum_le_sum
    intro v _
    by_cases h' : 3≤degree g v
    · simp only [h',if_true,mul_one]; omega
    · simpa [h'] using hp v
  rw [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_boole] at h
  simpa [High,Nat.mul_comm] using h


#print axioms sum_forced_le
#print axioms native_edges_covered
#print axioms high_degree_sum_lower
end
end LovaszMin.ElevenCount
