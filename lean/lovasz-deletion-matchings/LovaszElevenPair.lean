import LovaszElevenCount
namespace LovaszMin.ElevenPair
open ElevenCount FourSmallGeneral Classical BasisCatalog
open FourNineUnique (fourUnion mem_fourUnion fourUnion_card_le)
open FourNineThreeUniqueCount (multiplicity overlap incidence_exact)
open scoped BigOperators
noncomputable section
variable {q : Test→W} {g : Graph 11} {ms : Test→W→W}

def selectedEdges (m : W→W) : Finset (Sym2 W) :=
  (Lows m).image (fun a=>s(a,m a))

theorem selected_mate {r : W} {m : W→W}
    (hm : Matching g (some r) m) {a b : W} (hab : a≠b) :
    s(a,b)∈selectedEdges m → m a=b := by
  intro he
  obtain ⟨u,hu,h⟩ := Finset.mem_image.mp he
  rcases Sym2.eq_iff.mp h with ⟨h1,h2⟩|⟨h1,h2⟩
  · simpa [h1] using h2
  · exact mate_symm hm hab.symm (by simpa [h1] using h2)

theorem selected_mem {r : W} {m : W→W} (hm : Matching g (some r) m)
    {v : W} (hv : v≠r) : s(v,m v)∈selectedEdges m := by
  have hn := matching_noFixed hm (fun h=>hv (Option.some.inj h).symm)
  rcases lt_or_gt_of_ne hn.symm with hl|hl
  · exact Finset.mem_image.mpr ⟨v,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hl⟩,rfl⟩
  · have hi := BasisCatalog.mate_involution hm v
    have he : s(m v,m (m v)) = s(v,m v) := by rw [hi,Sym2.eq_swap]
    have hlo : m v<m (m v) := by rwa [hi]
    exact Finset.mem_image.mpr ⟨m v,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hlo⟩,he⟩

theorem selected_card {r : W} {m : W→W} (hm : Matching g (some r) m) :
    (selectedEdges m).card=5 := by
  rw [selectedEdges,Finset.card_image_of_injOn,matching_lows_five hm]
  intro a ha b hb he
  rcases Sym2.eq_iff.mp he with h|⟨h1,h2⟩
  · exact h.1
  · have ha' := (Finset.mem_filter.mp ha).2
    have hb' := (Finset.mem_filter.mp hb).2
    rw [h2] at ha'
    rw [←h1] at hb'
    exact False.elim ((lt_asymm ha' hb') )

theorem forced_exact (hmin : MinimalT g (some∘q))
    (hm : ∀ i,Matching g (some (q i)) (ms i)) :
    (decode g).edgeFinset=fourUnion (forceEdges g q ms) := by
  apply Finset.Subset.antisymm (native_edges_covered hmin hm)
  intro e he
  obtain ⟨i,hi⟩ := (mem_fourUnion (forceEdges g q ms) e).mp he
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hi
  have hl := (Finset.mem_filter.mp ha).2.1
  have hr : some (q i)≠some a := by
    intro h
    have hfix := (hm i).1 a h
    rw [hfix] at hl
    exact (lt_irrefl _) hl
  exact SimpleGraph.mem_edgeFinset.mpr ((hm i).2 a hr).2.2

theorem force_subset (i : Test) : forceEdges g q ms i ⊆ selectedEdges (ms i) := by
  apply Finset.image_subset_image
  intro u hu
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hu).2.1⟩

theorem unique_force_eq (hm : ∀ i,Matching g (some (q i)) (ms i))
    {i : Test} (hi : UniqueRoot g q ms i) :
    forceEdges g q ms i=selectedEdges (ms i) := by
  apply Finset.Subset.antisymm (force_subset i)
  intro e he
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp he
  have hl := (Finset.mem_filter.mp ha).2
  refine Finset.mem_image.mpr ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hl,?_⟩,rfl⟩
  rintro ⟨m,hM⟩
  have h := hi m (matching_remove_original hM)
  have hd : some (q i)≠some a := by
    intro heq
    rw [(hm i).1 a heq] at hl
    exact (lt_irrefl _) hl
  have he := (hM.2 a hd).2.2
  rw [h] at he
  simp [removeEdge] at he

theorem selected_exact (hmin : MinimalT g (some∘q))
    (hm : ∀ i,Matching g (some (q i)) (ms i)) :
    (decode g).edgeFinset=fourUnion (fun i=>selectedEdges (ms i)) := by
  apply Finset.Subset.antisymm
  · rw [forced_exact hmin hm]
    intro e he
    obtain ⟨i,hi⟩ := (mem_fourUnion _ _).mp he
    exact (mem_fourUnion _ _).mpr ⟨i,force_subset i hi⟩
  · intro e he
    obtain ⟨i,hi⟩ := (mem_fourUnion _ _).mp he
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hi
    have hl := (Finset.mem_filter.mp ha).2
    have hr : some (q i)≠some a := by
      intro h
      rw [(hm i).1 a h] at hl
      exact (lt_irrefl _) hl
    exact SimpleGraph.mem_edgeFinset.mpr ((hm i).2 a hr).2.2

theorem degree_sum (g : Graph 11) :
    (∑ v : W,degree g v)=2*(decode g).edgeFinset.card := by
  simp_rw [FourGenericContractionDegree.degree_decode_generic]
  exact (decode g).sum_degrees_eq_twice_card_edges

theorem edges_lower (hhigh : ∀ v,(∀ i,v≠q i)→3≤degree g v)
    (hpos : ∀ v,2≤degree g v) : 15≤(decode g).edgeFinset.card := by
  have hc := FourGenericRootReduction.nonroot_high_lower g q hhigh
  have hR : (RootSet q).card≤4 := Finset.card_image_le.trans (by simp)
  have hs := high_degree_sum_lower g 2 (by decide) hpos
  rw [degree_sum] at hs
  omega

/-- Three appearances of the same edge would leave a nonroot with at
most two distinct mates, or a root with at most one real mate. -/
theorem no_triple_selected
    (hm : ∀ i,Matching g (some (q i)) (ms i)) (hmin : MinimalT g (some∘q))
    (hhigh : ∀ v,(∀ i,v≠q i)→3≤degree g v) (hpos : ∀ v,2≤degree g v)
    {i j k : Test} (hij : i≠j) (hik : i≠k) (hjk : j≠k)
    {e : Sym2 W} (hi : e∈selectedEdges (ms i)) (hj : e∈selectedEdges (ms j))
    (hk : e∈selectedEdges (ms k)) : False := by
  obtain ⟨a,b⟩ := e
  have he : s(a,b)∈(decode g).edgeFinset := by
    rw [selected_exact hmin hm]
    exact (mem_fourUnion _ _).mpr ⟨i,hi⟩
  have hab : a≠b := adj_ne (SimpleGraph.mem_edgeFinset.mp he)
  have hmi := selected_mate (hm i) hab hi
  have hmj := selected_mate (hm j) hab hj
  have hmk := selected_mate (hm k) hab hk
  let T : Finset Test := ((Finset.univ.erase i).erase j).erase k
  have hjm : j∈(Finset.univ : Finset Test).erase i := by simp [hij.symm]
  have hkm : k∈((Finset.univ : Finset Test).erase i).erase j := by simp [hik.symm,hjk.symm]
  have hT : T.card=1 := by
    dsimp [T]
    rw [Finset.card_erase_of_mem hkm,Finset.card_erase_of_mem hjm,
      Finset.card_erase_of_mem (Finset.mem_univ i)]
    decide
  have hcover (x : W) (hx : g.adj a x=true) : x=b ∨ ∃ l∈T,ms l a=x := by
    obtain ⟨l,hl⟩ := matched_partner_coverT hmin ms hm a x hx
    by_cases hli : l=i
    · subst l;exact Or.inl (hl.symm.trans hmi)
    by_cases hlj : l=j
    · subst l;exact Or.inl (hl.symm.trans hmj)
    by_cases hlk : l=k
    · subst l;exact Or.inl (hl.symm.trans hmk)
    exact Or.inr ⟨l,by simp [T,hli,hlj,hlk],hl⟩
  by_cases hroot : ∃ r,q r=a
  · obtain ⟨r,hr⟩ := hroot
    have hrfix := (hm r).1 a (congrArg some hr)
    have hri : r≠i := by
      intro h;subst r;exact hab (hrfix.symm.trans hmi)
    have hrj : r≠j := by
      intro h;subst r;exact hab (hrfix.symm.trans hmj)
    have hrk : r≠k := by
      intro h;subst r;exact hab (hrfix.symm.trans hmk)
    have hrT : r∈T := by simp [T,hri,hrj,hrk]
    have hsub : Finset.univ.filter (fun x=>g.adj a x=true) ⊆ ({b}:Finset W) := by
      intro x hx
      have hx' := (Finset.mem_filter.mp hx).2
      rcases hcover x hx' with he|⟨l,hlT,hl⟩
      · exact Finset.mem_singleton.mpr he
      · have hle := Finset.card_le_one.mp (by omega : T.card≤1) l hlT r hrT
        subst l
        rw [hrfix] at hl
        rw [←hl,g.loopless] at hx'
        contradiction
    have hc := Finset.card_le_card hsub
    rw [←FourSmall.degree_eq_filter_card] at hc
    simp at hc
    have h := hpos a
    omega
  · have hu : ∀ i,a≠q i := fun i e=>hroot ⟨i,e.symm⟩
    have hsub : Finset.univ.filter (fun x=>g.adj a x=true) ⊆
        insert b (T.image fun l=>ms l a) := by
      intro x hx
      rcases hcover x (Finset.mem_filter.mp hx).2 with he|⟨l,hl,hm'⟩
      · exact Finset.mem_insert.mpr (Or.inl he)
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_image.mpr ⟨l,hl,hm'⟩))
    have hc := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
    have hTi : (T.image fun l=>ms l a).card≤T.card := Finset.card_image_le
    rw [←FourSmall.degree_eq_filter_card] at hc
    have hh := hhigh a hu
    omega

/-- If an edge belongs to two different selected families, it contributes
at least one to the exact duplicate-incidence count. -/
theorem pair_inter_overlap {α : Type*} [DecidableEq α]
    (F : Test→Finset α) {i j : Test} (hij : i≠j) :
    (F i∩F j).card≤overlap F := by
  have hs : F i∩F j⊆fourUnion F := by
    intro e he
    exact (mem_fourUnion F e).mpr ⟨i,(Finset.mem_inter.mp he).1⟩
  have hd (e : α) (he : e∈F i∩F j) : 2≤multiplicity F e := by
    have hsub : ({i,j}:Finset Test) ⊆ Finset.univ.filter (fun t=>e∈F t) := by
      intro t ht
      have h : t=i∨t=j := by simpa using ht
      rcases h with rfl|rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_inter.mp he).1⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_inter.mp he).2⟩
    have hc := Finset.card_le_card hsub
    simpa [hij,multiplicity] using hc
  calc
    _ = ∑ e∈F i∩F j,(1:Nat) := by simp
    _ ≤ ∑ e∈F i∩F j,(multiplicity F e-1) := by
      apply Finset.sum_le_sum
      intro e he
      have h := hd e he
      omega
    _ ≤ overlap F := Finset.sum_le_sum_of_subset (f:=fun e=>multiplicity F e-1) hs

theorem three_pair_overlap {α : Type*} [DecidableEq α]
    (F : Test→Finset α) {i j k : Test} (hij : i≠j) (hik : i≠k) (hjk : j≠k)
    (htr : ∀ e,e∈F i→e∈F j→e∈F k→False) :
    (F i∩F j).card+(F i∩F k).card+(F j∩F k).card≤overlap F := by
  let A:=F i∩F j
  let B:=F i∩F k
  let C:=F j∩F k
  have hab : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro e ha hb
    exact htr e (Finset.mem_inter.mp ha).1 (Finset.mem_inter.mp ha).2 (Finset.mem_inter.mp hb).2
  have hac : Disjoint (A∪B) C := by
    rw [Finset.disjoint_left]
    intro e he hc
    rcases Finset.mem_union.mp he with ha|hb
    · exact htr e (Finset.mem_inter.mp ha).1 (Finset.mem_inter.mp hc).1 (Finset.mem_inter.mp hc).2
    · exact htr e (Finset.mem_inter.mp hb).1 (Finset.mem_inter.mp hc).1 (Finset.mem_inter.mp hc).2
  have hs : A∪B∪C⊆fourUnion F := by
    intro e he
    rcases Finset.mem_union.mp he with hab'|hc
    · rcases Finset.mem_union.mp hab' with ha|hb
      · exact (mem_fourUnion F e).mpr ⟨i,(Finset.mem_inter.mp ha).1⟩
      · exact (mem_fourUnion F e).mpr ⟨i,(Finset.mem_inter.mp hb).1⟩
    · exact (mem_fourUnion F e).mpr ⟨j,(Finset.mem_inter.mp hc).1⟩
  have hd' (a b : Test) (hne : a≠b) {e : α} (ha : e∈F a) (hb : e∈F b) :
      2≤multiplicity F e := by
    have hs : ({a,b}:Finset Test)⊆Finset.univ.filter (fun t=>e∈F t) := by
      intro t ht
      have h : t=a∨t=b := by simpa using ht
      rcases h with rfl|rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb⟩
    have hc := Finset.card_le_card hs
    simpa [hne,multiplicity] using hc
  have hd (e : α) (he : e∈A∪B∪C) : 2≤multiplicity F e := by
    rcases Finset.mem_union.mp he with hab'|hc
    · rcases Finset.mem_union.mp hab' with ha|hb
      · exact hd' i j hij (Finset.mem_inter.mp ha).1 (Finset.mem_inter.mp ha).2
      · exact hd' i k hik (Finset.mem_inter.mp hb).1 (Finset.mem_inter.mp hb).2
    · exact hd' j k hjk (Finset.mem_inter.mp hc).1 (Finset.mem_inter.mp hc).2
  change A.card+B.card+C.card≤overlap F
  rw [←Finset.card_union_of_disjoint hab,←Finset.card_union_of_disjoint hac]
  calc
    _ = ∑ e∈A∪B∪C,(1:Nat) := by simp
    _ ≤ ∑ e∈A∪B∪C,(multiplicity F e-1) := by
      apply Finset.sum_le_sum
      intro e he
      have h := hd e he
      omega
    _ ≤ overlap F := Finset.sum_le_sum_of_subset (f:=fun e=>multiplicity F e-1) hs

theorem unique_pair_small_overlap
    (hm : ∀ i,Matching g (some (q i)) (ms i)) (hmin : MinimalT g (some∘q))
    (hhigh : ∀ v,(∀ i,v≠q i)→3≤degree g v) (hpos : ∀ v,2≤degree g v) :
    ∃ i j : Test,i≠j ∧ UniqueRoot g q ms i ∧ UniqueRoot g q ms j ∧
       (selectedEdges (ms i)∩selectedEdges (ms j)).card≤1 := by
  have hE := edges_lower hhigh hpos
  have hforce := sum_forced_le g q ms hm
  have hF := fourUnion_card_le (forceEdges g q ms)
  rw [←forced_exact hmin hm] at hF
  let U := uniqueSet g q ms
  have hU : 2≤U.card := by
    change 2≤(uniqueSet g q ms).card
    have hbound := hE.trans (hF.trans hforce)
    omega
  by_cases h2 : U.card=2
  · obtain ⟨i,hi,j,hj,hij⟩ := Finset.one_lt_card.mp (by omega : 1<U.card)
    have hui := (Finset.mem_filter.mp hi).2
    have huj := (Finset.mem_filter.mp hj).2
    have hsum := incidence_exact (forceEdges g q ms)
    rw [←forced_exact hmin hm] at hsum
    have hO := pair_inter_overlap (forceEdges g q ms) hij
    rw [unique_force_eq hm hui,unique_force_eq hm huj] at hO
    refine ⟨i,j,hij,hui,huj,?_⟩
    change (uniqueSet g q ms).card=2 at h2
    rw [hsum] at hforce
    omega
  · obtain ⟨i,hi,j,hj,k,hk,hij,hik,hjk⟩ := Finset.two_lt_card.mp (by omega : 2<U.card)
    have hui := (Finset.mem_filter.mp hi).2
    have huj := (Finset.mem_filter.mp hj).2
    have huk := (Finset.mem_filter.mp hk).2
    let F := fun l=>selectedEdges (ms l)
    have hsum := incidence_exact F
    have htotal : (∑ i : Test,(F i).card)=20 := by
      have hc (i : Test) : (F i).card=5 := selected_card (hm i)
      simp [hc]
    rw [htotal,←selected_exact hmin hm] at hsum
    have hO := three_pair_overlap F hij hik hjk
      (fun e he1 he2 he3=>no_triple_selected hm hmin hhigh hpos hij hik hjk he1 he2 he3)
    by_cases hij' : (F i∩F j).card≤1
    · exact ⟨i,j,hij,hui,huj,hij'⟩
    by_cases hik' : (F i∩F k).card≤1
    · exact ⟨i,k,hik,hui,huk,hik'⟩
    refine ⟨j,k,hjk,huj,huk,?_⟩
    change (F j∩F k).card≤1
    omega

#print axioms selected_exact
#print axioms no_triple_selected
#print axioms unique_pair_small_overlap
end
end LovaszMin.ElevenPair

