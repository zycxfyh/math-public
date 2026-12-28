import LovaszFourSmallGeneral
import LovaszBasisInverse

namespace LovaszMin.FourGenericPrune
open Classical BasisCatalog
noncomputable section

/-- A retained matching is monotone under addition of edges. -/
theorem matching_mono {n : Nat} {g h : Graph n}
    (hle : ∀ x y, g.adj x y = true → h.adj x y = true)
    {d : Option (Fin n)} {m : Fin n → Fin n} (hm : Matching g d m) :
    Matching h d m := by
  refine ⟨hm.1, ?_⟩
  intro x hx
  obtain ⟨h1,h2,h3⟩ := hm.2 x hx
  exact ⟨h1,h2,hle _ _ h3⟩

theorem avoid_mono {n : Nat} {g h : Graph n}
    (hle : ∀ x y, g.adj x y = true → h.adj x y = true)
    {a b : Fin n} {d : Option (Fin n)}
    (hp : Perfect (removeEdge g a b) d) :
    Perfect (removeEdge h a b) d := by
  obtain ⟨m,hm⟩ := hp
  refine ⟨m, matching_mono ?_ hm⟩
  intro x y he
  simp only [removeEdge, Bool.and_eq_true] at he ⊢
  exact ⟨hle _ _ he.1,he.2⟩

/-- No supergraph can rescue the necessity of an edge already avoidable
by every deletion test. Exact monotone prefix pruning. -/
theorem unforced_edge_monotone {n t : Nat} {g h : Graph n}
    {ds : Fin t → Option (Fin n)} {a b : Fin n}
    (hle : ∀ x y, g.adj x y = true → h.adj x y = true)
    (he : g.adj a b = true)
    (havoid : ∀ i, Perfect (removeEdge g a b) (ds i)) :
    ¬ MinimalT h ds := by
  intro hm
  obtain ⟨i,hi⟩ := hm a b (hle _ _ he)
  exact hi (avoid_mono hle (havoid i))

theorem forced_orientation {n : Nat} {g : Graph n}
    {a b : Fin n} {d : Option (Fin n)}
    (h : ¬ Perfect (removeEdge g a b) d)
    {m : Fin n → Fin n} (hm : Matching g d m) : m a = b := by
  by_contra hno
  have hno' : m b ≠ a := by
    intro he
    have hi : m (m b)=b := by
      by_cases hd : d=some b
      · simp [(hm.1 b hd)]
      · exact (hm.2 b hd).2.1
    rw [he] at hi
    exact hno hi
  exact h ⟨m,matching_survives hm hno hno'⟩

/-- The last viable color must use an edge already avoidable in every
other color. Full monotone argument, not candidate solver syntax. -/
theorem last_owner_required {n t : Nat} {g h : Graph n}
    {ds : Fin t → Option (Fin n)} {a b : Fin n} {j : Fin t}
    (hle : ∀ x y, g.adj x y = true → h.adj x y = true)
    (he : g.adj a b = true)
    (havoid : ∀ i, i ≠ j → Perfect (removeEdge g a b) (ds i))
    (hm : MinimalT h ds) {m : Fin n → Fin n}
    (hM : Matching h (ds j) m) : m a = b := by
  obtain ⟨i, hi⟩ := hm a b (hle _ _ he)
  have hji : i = j := by
    by_contra hn
    exact hi (avoid_mono hle (havoid i hn))
  subst i
  exact forced_orientation hi hM

/-- At degree four, any four selected original matchings have four distinct
mates: a duplicate would leave at most three distinct incident neighbors. -/
theorem degree_four_selected_mates_injective {n : Nat} {g : Graph n}
    {ds : Fin 4 → Option (Fin n)} {ms : Fin 4 → Fin n → Fin n}
    (hm : MinimalT g ds) (hms : ∀ i, Matching g (ds i) (ms i))
    {v : Fin n} (hd : degree g v = 4) :
    Function.Injective (fun i => ms i v) := by
  classical
  intro i j hij
  by_contra hne
  have hc := FourSmallGeneral.rootset_card_lt_of_repeat
    (q := fun k => ms k v) hne hij
  have hsub : Finset.univ.filter (fun b => g.adj v b = true) ⊆
      FourSmallGeneral.RootSet (fun k => ms k v) := by
    intro b hb
    obtain ⟨k,hk⟩ := matched_partner_coverT hm ms hms v b (Finset.mem_filter.mp hb).2
    exact Finset.mem_image.mpr ⟨k,Finset.mem_univ k,hk⟩
  have hh := Finset.card_le_card hsub
  rw [FourSmall.degree_eq_filter_card] at hd
  omega

theorem degree_four_not_deleted {n : Nat} {g : Graph n}
    {ds : Fin 4 → Option (Fin n)} {ms : Fin 4 → Fin n → Fin n}
    (hm : MinimalT g ds) (hms : ∀ i,Matching g (ds i) (ms i))
    {v : Fin n} (hd : degree g v = 4) (i : Fin 4) :
    ds i ≠ some v := by
  classical
  intro he
  have hself := (hms i).1 v he
  have hsub : Finset.univ.filter (fun b => g.adj v b = true) ⊆
      (Finset.univ.erase i).image (fun k => ms k v) := by
    intro b hb
    have hadj := (Finset.mem_filter.mp hb).2
    obtain ⟨j,hj⟩ := matched_partner_coverT hm ms hms v b hadj
    have hji : j ≠ i := by
      intro heq
      subst j
      rw [←hj,hself,g.loopless] at hadj
      contradiction
    exact Finset.mem_image.mpr ⟨j,Finset.mem_erase.mpr ⟨hji,Finset.mem_univ j⟩,hj⟩
  have hc := (Finset.card_le_card hsub).trans Finset.card_image_le
  rw [Finset.card_erase_of_mem (Finset.mem_univ i)] at hc
  rw [FourSmall.degree_eq_filter_card] at hd
  simp at hc
  omega

/-- In degree four, the mate for a test is forced even when the rest of the
matching is not unique. This licenses the exact v-mate prefix rejection. -/
theorem degree_four_mate_forced {n : Nat} {g : Graph n}
    {ds : Fin 4 → Option (Fin n)} {ms : Fin 4 → Fin n → Fin n}
    (hm : MinimalT g ds) (hms : ∀ i,Matching g (ds i) (ms i))
    {v : Fin n} (hd : degree g v = 4) (i : Fin 4)
    {m : Fin n → Fin n} (hm' : Matching g (ds i) m) :
    m v = ms i v := by
  classical
  let alt : Fin 4 → Fin n → Fin n := fun k => if k = i then m else ms k
  have ha : ∀ k,Matching g (ds k) (alt k) := by
    intro k
    by_cases hk : k=i
    · subst k
      simpa [alt] using hm'
    · simpa [alt,hk] using hms k
  have hinj := degree_four_selected_mates_injective hm ha hd
  have hret := degree_four_not_deleted hm hms hd i
  have he := (hm'.2 v hret).2.2
  obtain ⟨j,hj⟩ := matched_partner_coverT hm ms hms v (m v) he
  by_contra hne
  have hij : i ≠ j := by
    intro heq
    subst j
    exact hne hj.symm
  have hsame : alt i v = alt j v := by simp [alt,hij.symm,hj]
  exact hij (hinj hsame)

/-- The two local geometry obligations hold at ANY size, with four singleton
deletion tests and repeated roots allowed. No global exclusion is assumed. -/
theorem unmarked_mid_no_triangle {n : Nat} {g : Graph n}
    {q : Fin 4 → Fin n}
    (ha : ∀ i,Perfect g (some (q i))) (hm : MinimalT g (some ∘ q))
    {u a b : Fin n} (hu : ∀ i,u ≠ q i) (hmid : Mid g u a b) :
    g.adj a b ≠ true := by
  intro eab
  obtain ⟨i,hi⟩ := hm a b eab
  obtain ⟨m,hM⟩ := ha i
  have hab := forced_orientation hi hM
  have hba := mate_symm hM hmid.1 hab
  have hret : some (q i) ≠ some u := fun h=>hu i (Option.some.inj h).symm
  have eu := (hM.2 u hret).2.2
  have hua : u≠a := adj_ne ((hmid.2 a).mpr (Or.inl rfl))
  have hub : u≠b := adj_ne ((hmid.2 b).mpr (Or.inr rfl))
  rcases (hmid.2 _).mp eu with hma|hmb
  · have h := mate_symm hM hua hma
    exact hub (h.symm.trans hab)
  · have h := mate_symm hM hub hmb
    exact hua (h.symm.trans hba)

theorem unmarked_mid_no_common_neighbor {n : Nat} {g : Graph n}
    {q : Fin 4 → Fin n}
    (ha : ∀ i,Perfect g (some (q i))) (hm : MinimalT g (some ∘ q))
    {u a b x : Fin n} (hu : ∀ i,u ≠ q i) (hmid : Mid g u a b)
    (hxu : x≠u) (exa : g.adj a x=true) : g.adj b x≠true := by
  intro exb
  obtain ⟨i,hi⟩ := hm a x exa
  obtain ⟨m,hM⟩ := ha i
  have hax := forced_orientation hi hM
  have hua : u≠a := adj_ne ((hmid.2 a).mpr (Or.inl rfl))
  have hub : u≠b := adj_ne ((hmid.2 b).mpr (Or.inr rfl))
  have hret : some (q i) ≠ some u := fun h=>hu i (Option.some.inj h).symm
  have hum : m u=b := by
    rcases (hmid.2 _).mp (hM.2 u hret).2.2 with hma|hmb
    · have ham := mate_symm hM hua hma
      exact False.elim (hxu (hax.symm.trans ham))
    · exact hmb
  obtain ⟨p,hp,hnew⟩ := four_switch hM (adj_ne exa) hua.symm hmid.1
    hxu (adj_ne exb).symm hub hax hum
    (adj_symm ((hmid.2 a).mpr (Or.inl rfl))) (adj_symm exb)
  exact hxu ((forced_orientation hi hp).symm.trans hnew)

/-- A marked leaf forces its neighbor to be unmarked and exactly 2-valent,
for four distinct singleton tests. In particular the marked leaf is not an
unaccounted exception to the local contraction reduction. -/
theorem marked_leaf_neighbor_mid {n : Nat} {g : Graph n}
    {q : Fin 4 → Fin n} (hq : Function.Injective q)
    (ha : ∀ i,Perfect g (some (q i))) (hm : MinimalT g (some ∘ q))
    {i : Fin 4} {u : Fin n} (hl : Leaf g (q i) u) :
    (∀ j,u≠q j) ∧ ∃ a,Mid g u (q i) a := by
  let ms := fun j => Classical.choose (ha j)
  have hms : ∀ j,Matching g ((some ∘ q) j) (ms j) :=
    fun j=>Classical.choose_spec (ha j)
  have hlu : q i ≠ u := adj_ne ((hl u).mpr rfl)
  have hu : ∀ j,u≠q j := by
    intro j he
    have hret : some (q j) ≠ some (q i) := by
      intro h
      exact hlu ((Option.some.inj h).symm.trans he.symm)
    have h := (hms j).2 (q i) hret
    have hmj : ms j (q i)=u := (hl _).mp h.2.2
    rw [hmj] at h
    exact h.1 (congrArg some he.symm)
  let a := ms i u
  have ha' := (hms i).2 u (fun e=>hu i (Option.some.inj e).symm)
  have hla : q i≠a := fun e=>ha'.1 (congrArg some e)
  have hother (j : Fin 4) (hj : j≠i) : ms j u=q i := by
    have hret : some (q j) ≠ some (q i) := fun e=>hj (hq (Option.some.inj e))
    have hmj : ms j (q i)=u := (hl _).mp ((hms j).2 (q i) hret).2.2
    exact mate_symm (hms j) hlu hmj
  refine ⟨hu,a,hla,?_⟩
  intro w
  constructor
  · intro he
    obtain ⟨j,hj⟩ := matched_partner_coverT hm ms hms u w he
    by_cases hji : j=i
    · subst j
      exact Or.inr hj.symm
    · exact Or.inl (hj.symm.trans (hother j hji))
  · intro hw
    rcases hw with hw|hw
    · rw [hw]
      exact adj_symm ((hl u).mpr rfl)
    · rw [hw]
      exact ha'.2.2

#print axioms unforced_edge_monotone
#print axioms last_owner_required
#print axioms degree_four_mate_forced
#print axioms unmarked_mid_no_triangle
#print axioms unmarked_mid_no_common_neighbor
#print axioms marked_leaf_neighbor_mid
end
end LovaszMin.FourGenericPrune

