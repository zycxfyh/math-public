/-
Lovasz–Plummer singleton-root basis catalog, t=3, three distinct singleton marks.
UNCOMPILED Lean proof candidate; no new graph census and no claim of completed
basis classification. Reuses LovaszMin.Graph/Matching/Minimal from the already
kernel-checked LovaszMatching (transitively LovaszFoundation/LovaszMinimal)
modules in the prior work, including the Mathlib-native matching bridge.
Core mathematical reduction follows our existing CATALOG.md, which extends
He, Two conjectures on perfect matchings in vertex-deleted subgraphs,
Lemma 4.1 and Corollary 4.2 (https://arxiv.org/html/2612.41226v1).
-/
import LovaszMatching
import Mathlib.Tactic.ByContra
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image

namespace LovaszMin.BasisCatalog

abbrev I := Fin 3
def marks {n : ℕ} (r : I → Fin n) : I → Option (Fin n) :=
  fun i => some (r i)

/-- Actual adjacency, not a shadow graph or a different matching definition. -/
def Leaf {n : ℕ} (g : Graph n) (v u : Fin n) : Prop :=
  ∀ w, g.adj v w = true ↔ w = u

def Mid {n : ℕ} (g : Graph n) (v a b : Fin n) : Prop :=
  a ≠ b ∧ ∀ w, g.adj v w = true ↔ w = a ∨ w = b

def NonRoot {n : ℕ} (r : I → Fin n) (v : Fin n) : Prop :=
  ∀ i, v ≠ r i

def U {n : ℕ} (g : Graph n) (r : I → Fin n) (v : Fin n) : Prop :=
  NonRoot r v ∧ ∃ a b, Mid g v a b

/-- These are two *necessary* reduced-basis properties, not a replacement
    for Lovasz's generation relation. Their derivation from the original
    basis definition via inverse operations must be proved separately. -/
def NoFreeK2 {n : ℕ} (g : Graph n) (r : I → Fin n) : Prop :=
  ∀ v w, NonRoot r v → NonRoot r w → Leaf g v w → Leaf g w v → False

def IndependentU {n : ℕ} (g : Graph n) (r : I → Fin n) : Prop :=
  ∀ v w, U g r v → U g r w → g.adj v w ≠ true

theorem adj_ne {n : ℕ} {g : Graph n} {u v : Fin n}
    (he : g.adj u v = true) : u ≠ v := by
  intro h
  subst v
  simp [g.loopless] at he

theorem adj_symm {n : ℕ} {g : Graph n} {u v : Fin n}
    (he : g.adj u v = true) : g.adj v u = true := by
  rw [g.symm v u]
  exact he

/-- A genuine used directed edge in the existing involutive matching
    occurs in both orientations. This also rules out used deleted roots. -/
theorem mate_symm {n : ℕ} {g : Graph n} {d : Option (Fin n)}
    {m : Fin n → Fin n} (hm : Matching g d m) {u v : Fin n}
    (hne : u ≠ v) (h : m u = v) : m v = u := by
  have hu : d ≠ some u := by
    intro hd
    exact hne ((hm.1 u hd).symm.trans h)
  have hi := (hm.2 u hu).2.1
  rwa [h] at hi

theorem edge_forced {n : ℕ} {g : Graph n}
    {r : I → Fin n} (hmin : Minimal g (marks r))
    {u v : Fin n} (he : g.adj u v = true) :
    ∃ i : I, ∀ m, Matching g (some (r i)) m → m u = v ∧ m v = u := by
  obtain ⟨i,hi⟩ := hmin u v he
  refine ⟨i, fun m hm => ?_⟩
  have hne := adj_ne he
  by_contra hn
  have hab : m u ≠ v := fun h => hn ⟨h, mate_symm hm hne h⟩
  have hba : m v ≠ u := fun h => hn ⟨mate_symm hm hne.symm h,h⟩
  exact hi ⟨m, matching_survives hm hab hba⟩

theorem edge_chosen {n : ℕ} {g : Graph n}
    {r : I → Fin n} {ms : I → Fin n → Fin n}
    (hmin : Minimal g (marks r))
    (hm : ∀ i, Matching g (some (r i)) (ms i))
    {u v : Fin n} (he : g.adj u v = true) :
    ∃ i : I, ms i u = v := by
  obtain ⟨i, hi⟩ := edge_forced hmin he
  exact ⟨i, (hi (ms i) (hm i)).1⟩

private theorem three_cover :
    ∀ i j k l : I, i ≠ j → i ≠ k → j ≠ k →
      l = i ∨ l = j ∨ l = k := by decide

private theorem three_other :
    ∀ i j : I, i ≠ j → ∃ k : I, i ≠ k ∧ j ≠ k := by decide

private theorem two_remaining :
    ∀ i j k l : I, i ≠ j → i ≠ k → j ≠ k → l ≠ i →
      l = j ∨ l = k := by decide

theorem no_isolated {n : ℕ} {g : Graph n} {r : I → Fin n}
    (hinj : Function.Injective r)
    (hm : ∀ i, Perfect g (some (r i))) (v : Fin n) :
    ∃ w, g.adj v w = true := by
  have hi : ∃ i : I, v ≠ r i := by
    by_cases h : v = r 0
    · refine ⟨1, ?_⟩
      intro h1
      have h01 := hinj (h.symm.trans h1)
      exact (by decide : (0 : I) ≠ 1) h01
    · exact ⟨0, h⟩
  obtain ⟨i, hi⟩ := hi
  obtain ⟨m, hm'⟩ := hm i
  exact ⟨m v, (hm'.2 v (fun h => hi (Option.some.inj h).symm)).2.2⟩

/-- A leaf outside all three marks would force an isolated unmarked
    K2: deleting a marked neighbor is impossible. This is the special
    r=1 distinction in He Corollary 4.2. -/
theorem no_unmarked_leaf {n : ℕ} {g : Graph n} {r : I → Fin n}
    {ms : I → Fin n → Fin n}
    (hmin : Minimal g (marks r)) (hm : ∀ i, Matching g (some (r i)) (ms i))
    (hno : NoFreeK2 g r) {v w : Fin n} (hv : NonRoot r v) (hl : Leaf g v w) :
    False := by
  have hret (i : I) : some (r i) ≠ some v := fun h => hv i (Option.some.inj h).symm
  have hvw (i : I) : ms i v = w := (hl _).mp (((hm i).2 v (hret i)).2.2)
  have hback (i : I) : ms i w = v := by
    exact mate_symm (hm i) (adj_ne ((hl w).mpr rfl)) (hvw i)
  have hw : NonRoot r w := by
    intro i h
    have hn := ((hm i).2 v (hret i)).1
    rw [hvw i,h] at hn
    exact hn rfl
  have hle : Leaf g w v := by
    intro z
    constructor
    · intro he
      obtain ⟨i, hi⟩ := edge_chosen hmin hm he
      exact hi.symm.trans (hback i)
    · rintro rfl
      exact adj_symm ((hl w).mpr rfl)
  exact hno v w hv hw hl hle

/-- At every nondeleted marked leaf, the pendant arm's outer edge
    is mandatory in any matching, not just the selected matchings. -/
theorem arm_other {n : ℕ} {g : Graph n} {r : I → Fin n}
    (hinj : Function.Injective r) {i j : I} (hij : j ≠ i)
    {mid : Fin n} (hleaf : Leaf g (r i) mid)
    {m : Fin n → Fin n} (hm : Matching g (some (r j)) m) :
    m (r i) = mid ∧ m mid = r i := by
  have hret : some (r j) ≠ some (r i) := fun h => hij (hinj (Option.some.inj h))
  have h := hm.2 (r i) hret
  have he := (hleaf _).mp h.2.2
  exact ⟨he, by simpa [he] using h.2.1⟩

/-- Deleting its marked leaf flips the arm: the middle vertex is forced
    to its inner attachment. This is the core matching-projection rule. -/
theorem arm_own {n : ℕ} {g : Graph n} {r : I → Fin n}
    {i : I} {mid attach : Fin n}
    (hmne : mid ≠ r i)
    (hmid : Mid g mid (r i) attach)
    {m : Fin n → Fin n} (hm : Matching g (some (r i)) m) :
    m mid = attach ∧ m attach = mid := by
  have hret : some (r i) ≠ some mid := fun h => hmne (Option.some.inj h).symm
  have h := hm.2 mid hret
  have he : m mid = attach := by
    rcases (hmid.2 _).mp h.2.2 with hr | ha
    · exact False.elim (h.1 (congrArg some hr.symm))
    · exact ha
  exact ⟨he, by simpa [he] using h.2.1⟩

/-- Every marked leaf has an unmarked middle vertex of degree two,
    and a distinct inner attachment. Derived directly from the 3 matchings
    and edge minimality (no maximum-order theorem is used). -/
theorem leaf_yields_arm {n : ℕ} {g : Graph n} {r : I → Fin n}
    {ms : I → Fin n → Fin n}
    (hinj : Function.Injective r)
    (hmin : Minimal g (marks r)) (hm : ∀ i, Matching g (some (r i)) (ms i))
    {i : I} {mid : Fin n} (hl : Leaf g (r i) mid) :
      NonRoot r mid ∧ ∃ attach, attach ≠ mid ∧ Mid g mid (r i) attach := by
  have he := (hl mid).mpr rfl
  have hMidRoot : mid ≠ r i := (adj_ne he).symm
  have hall : NonRoot r mid := by
    intro j hj
    by_cases hji : j=i
    · exact hMidRoot (hj.trans (congrArg r hji))
    · have hpair := (arm_other hinj hji hl (hm j)).1
      have hret : some (r j) ≠ some (r i) := fun h => hji (hinj (Option.some.inj h))
      have hn := ((hm j).2 (r i) hret).1
      rw [hpair,hj] at hn
      exact hn rfl
  let attach := ms i mid
  have hret : some (r i) ≠ some mid := fun h => hMidRoot (Option.some.inj h).symm
  have hMi := (hm i).2 mid hret
  have hn : r i ≠ attach := fun h => hMi.1 (congrArg some h)
  have hattach : attach ≠ mid := (matching_noFixed (hm i) hret)
  refine ⟨hall, attach, hattach, hn, fun z => ?_⟩
  constructor
  · intro hz
    obtain ⟨j,hj⟩ := edge_chosen hmin hm hz
    by_cases hji : j=i
    · subst j
      exact Or.inr hj.symm
    · exact Or.inl (hj.symm.trans (arm_other hinj hji hl (hm j)).2)
  · rintro (rfl | rfl)
    · exact adj_symm he
    · exact hMi.2.2

/-- Two distinct singleton roots cannot both be leaves of the same
    middle vertex. The third matching retains both roots. -/
theorem distinct_leaf_mid {n : ℕ} {g : Graph n} {r : I → Fin n}
    (hinj : Function.Injective r) {i j : I} (hij : i ≠ j)
    {v : Fin n} (hi : Leaf g (r i) v) (hj : Leaf g (r j) v)
    (ha : ∀ k, Perfect g (some (r k))) : False := by
  obtain ⟨k,hik,hjk⟩ := three_other i j hij
  obtain ⟨m,hm⟩ := ha k
  have h0 := (arm_other hinj hik.symm hi hm).2
  have h1 := (arm_other hinj hjk.symm hj hm).2
  exact hij (hinj (h0.symm.trans h1))

private theorem some_repeated {α : Type*} (f : I → α) (a b : α)
    (h : ∀ i, f i=a ∨ f i=b) :
    ∃ i j : I, i ≠ j ∧ f i=f j := by
  rcases h 0 with h0 | h0 <;> rcases h 1 with h1 | h1 <;>
    rcases h 2 with h2 | h2
  all_goals first
    | exact ⟨0,1,by decide,h0.trans h1.symm⟩
    | exact ⟨0,2,by decide,h0.trans h2.symm⟩
    | exact ⟨1,2,by decide,h1.trans h2.symm⟩

/-- Conversely every degree-two unmarked vertex of a reduced basis graph
    is an arm middle. The repeated color identifies the marked leaf.
    Independence and absence of a free K2 are explicit hypotheses here. -/
theorem mid_yields_leaf {n : ℕ} {g : Graph n} {r : I → Fin n}
    {ms : I → Fin n → Fin n}
    (hmin : Minimal g (marks r)) (hm : ∀ i, Matching g (some (r i)) (ms i))
    (hno : NoFreeK2 g r) (hind : IndependentU g r)
    {v : Fin n} (hv : U g r v) :
      ∃ i : I, Leaf g (r i) v := by
  obtain ⟨hvr,a,b,hab,hn⟩ := hv
  have hret (j : I) : some (r j) ≠ some v := fun h => hvr j (Option.some.inj h).symm
  have hmates (j : I) : ms j v=a ∨ ms j v=b :=
    (hn _).mp ((hm j).2 v (hret j)).2.2
  obtain ⟨i,j,hij,hSame⟩ := some_repeated (fun k => ms k v) a b hmates
  let w := ms i v
  have he : g.adj v w = true := ((hm i).2 v (hret i)).2.2
  have hi : ms i w=v := mate_symm (hm i) (adj_ne he) rfl
  have hj : ms j w=v := mate_symm (hm j) (adj_ne he) hSame.symm
  have hRoot : ∃ k, w=r k := by
    by_contra hnroot
    have hw : NonRoot r w := fun k h => hnroot ⟨k,h⟩
    obtain ⟨k,hik,hjk⟩ := three_other i j hij
    let z := ms k w
    have hwRet : some (r k) ≠ some w := fun h => hw k (Option.some.inj h).symm
    have hwz : g.adj w z = true := ((hm k).2 w hwRet).2.2
    have hcover (t : Fin n) (ht : g.adj w t=true) : t=v ∨ t=z := by
      obtain ⟨l,hl⟩ := edge_chosen hmin hm ht
      rcases three_cover i j k l hij hik hjk with rfl | rfl | rfl
      · exact Or.inl (hl.symm.trans hi)
      · exact Or.inl (hl.symm.trans hj)
      · exact Or.inr hl.symm
    by_cases hz : z=v
    · have hl : Leaf g w v := fun t => ⟨fun ht => (hcover t ht).elim id (fun h => h.trans hz),
          fun h => by rw [h]; exact adj_symm he⟩
      exact no_unmarked_leaf hmin hm hno hw hl
    · have hm' : Mid g w v z := ⟨(fun he => hz he.symm),fun t => ⟨hcover t,fun ht => by
          rcases ht with rfl | rfl
          · exact adj_symm he
          · exact hwz⟩⟩
      exact hind v w ⟨hvr,a,b,hab,hn⟩ ⟨hw,v,z,hm'⟩ he
  obtain ⟨k,hk⟩ := hRoot
  have hki : k ≠ i := by
    intro h
    subst k
    have hfix := (hm i).1 w (congrArg some hk.symm)
    exact (adj_ne he) ((hi.symm.trans hfix))
  have hkj : k ≠ j := by
    intro h
    subst k
    have hfix := (hm j).1 w (congrArg some hk.symm)
    exact (adj_ne he) ((hj.symm.trans hfix))
  refine ⟨k,fun x => ?_⟩
  rw [←hk]
  constructor
  · intro hx
    obtain ⟨l,hl⟩ := edge_chosen hmin hm hx
    have hlk : l≠k := by
      intro h
      subst l
      have hfix := (hm k).1 w (congrArg some hk.symm)
      exact (adj_ne hx) (hfix.symm.trans hl)
    rcases two_remaining k i j l hki hkj hij hlk with rfl | rfl
    · exact hl.symm.trans hi
    · exact hl.symm.trans hj
  · rintro rfl
    exact adj_symm he


/-- Core vertices are neither unmarked degree-two middles nor marked
    leaves. This set is intrinsic to the original rooted graph. -/
def MarkedLeaf {n : ℕ} (g : Graph n) (r : I → Fin n) (v : Fin n) : Prop :=
  ∃ i : I, v=r i ∧ ∃ w, Leaf g (r i) w

def CoreRetained {n : ℕ} (g : Graph n) (r : I → Fin n) (v : Fin n) : Prop :=
  ¬ U g r v ∧ ¬ MarkedLeaf g r v

theorem arm_attachment_retained {n : ℕ} {g : Graph n}
    {r : I → Fin n} (hinj : Function.Injective r)
    (ha : ∀ i, Perfect g (some (r i))) (hind : IndependentU g r)
    {i : I} {mid attach : Fin n} (hleaf : Leaf g (r i) mid)
    (hmid : U g r mid) (hshape : Mid g mid (r i) attach) :
    CoreRetained g r attach := by
  refine ⟨?_,?_⟩
  · intro hu
    exact hind mid attach hmid hu ((hshape.2 attach).mpr (Or.inr rfl))
  · rintro ⟨j,hj,w,hw⟩
    have hij : i≠j := by
      intro h
      subst j
      exact hshape.1 hj.symm
    have ha' : g.adj attach mid=true :=
      adj_symm ((hshape.2 attach).mpr (Or.inr rfl))
    have hwm : mid=w := (hw mid).mp (by simpa [hj] using ha')
    have hleaf' : Leaf g (r j) mid := by simpa [hwm] using hw
    exact distinct_leaf_mid hinj hij hleaf hleaf' ha

private theorem root_pair_excludes_two_colors :
    ∀ i j a b : I, a≠b → i≠a → i≠b → j≠a → j≠b → i=j := by decide

/-- The endpoint of a double-colored edge outside U must be a
    marked vertex. The unmatched third color either duplicates the
    same leaf (illegal free K2) or provides the second neighbor. -/
theorem double_color_nonmid_marked {n : ℕ} {g : Graph n} {r : I→Fin n}
    {ms : I→Fin n→Fin n}
    (hmin : Minimal g (marks r)) (hm : ∀ i, Matching g (some (r i)) (ms i))
    (hno : NoFreeK2 g r) {u v : Fin n} (hu : ¬ U g r u)
    {i j : I} (hij : i≠j) (hi : ms i u=v) (hj : ms j u=v) :
    ∃ k, u=r k := by
  by_contra hh
  have hnr : NonRoot r u := fun k h => hh ⟨k,h⟩
  obtain ⟨k,hik,hjk⟩ := three_other i j hij
  let z := ms k u
  have hr (l : I) : some (r l)≠some u := fun h => hnr l (Option.some.inj h).symm
  have heu : g.adj u v=true := by simpa [hi] using ((hm i).2 u (hr i)).2.2
  have hez : g.adj u z=true := ((hm k).2 u (hr k)).2.2
  have hcover (w : Fin n) (he : g.adj u w=true) : w=v ∨ w=z := by
    obtain ⟨l,hl⟩ := edge_chosen hmin hm he
    rcases three_cover i j k l hij hik hjk with rfl | rfl | rfl
    · exact Or.inl (hl.symm.trans hi)
    · exact Or.inl (hl.symm.trans hj)
    · exact Or.inr hl.symm
  by_cases h : z=v
  · have hleaf : Leaf g u v := fun w => ⟨fun hw => (hcover w hw).elim id (fun h' => h'.trans h),
        fun hw => by rw [hw]; exact heu⟩
    exact no_unmarked_leaf hmin hm hno hnr hleaf
  · apply hu
    refine ⟨hnr,v,z,(fun he => h he.symm),fun w => ⟨hcover w,?_⟩⟩
    rintro (rfl | rfl)
    · exact heu
    · exact hez

/-- The retained induced core of the original graph is single-colored:
    otherwise two endpoints outside U would be distinct marked roots,
    and each would forbid one of the three colors. -/
theorem retained_edges_single_color {n : ℕ} {g : Graph n} {r : I→Fin n}
    {ms : I→Fin n→Fin n} (hr : Function.Injective r)
    (hmin : Minimal g (marks r)) (hm : ∀ i, Matching g (some (r i)) (ms i))
    (hno : NoFreeK2 g r) {u v : Fin n} (hu : CoreRetained g r u)
    (hv : CoreRetained g r v) (he : g.adj u v=true)
    {i j : I} (hi : ms i u=v) (hj : ms j u=v) : i=j := by
  by_contra hij
  have huv := adj_ne he
  have hi' := mate_symm (hm i) huv hi
  have hj' := mate_symm (hm j) huv hj
  obtain ⟨a,ha⟩ := double_color_nonmid_marked hmin hm hno hu.1 hij hi hj
  obtain ⟨b,hb⟩ := double_color_nonmid_marked hmin hm hno hv.1 hij hi' hj'
  have hab : a≠b := fun hab => huv (ha.trans ((congrArg r hab).trans hb.symm))
  have nia : i≠a := by
    intro e
    subst a
    have hfix := (hm i).1 u (congrArg some ha.symm)
    exact huv (hfix.symm.trans hi)
  have nib : i≠b := by
    intro e
    subst b
    have hfix := (hm i).1 v (congrArg some hb.symm)
    exact huv.symm (hfix.symm.trans hi')
  have nja : j≠a := by
    intro e
    subst a
    have hfix := (hm j).1 u (congrArg some ha.symm)
    exact huv (hfix.symm.trans hj)
  have njb : j≠b := by
    intro e
    subst b
    have hfix := (hm j).1 v (congrArg some hb.symm)
    exact huv.symm (hfix.symm.trans hj')
  exact hij (root_pair_excludes_two_colors i j a b hab nia nib nja njb)

/-- Finite set of marked leaf indices. This is a property of G, not
    a hand-coded classification label. -/
noncomputable def leafIndices {n : ℕ} (g : Graph n) (r : I→Fin n) : Finset I := by
  classical
  exact Finset.univ.filter (fun i => ∃ v, Leaf g (r i) v)

theorem mem_leafIndices {n : ℕ} (g : Graph n) (r : I→Fin n) (i : I) :
    i∈leafIndices g r ↔ ∃ v, Leaf g (r i) v := by
  classical
  simp [leafIndices]

/-- Bijection between actual marked leaves and the unmarked degree-two
    middles. Everything follows from the local arm facts; no enumeration. -/
noncomputable def leafMiddleEquiv {n : ℕ} (g : Graph n) (r : I→Fin n)
    (hr : Function.Injective r) (hmin : Minimal g (marks r))
    (ms : I→Fin n→Fin n) (hm : ∀ i, Matching g (some (r i)) (ms i))
    (hno : NoFreeK2 g r) (hind : IndependentU g r) :
    {i : I // i∈leafIndices g r} ≃ {v : Fin n // U g r v} := by
  classical
  have hx (i : {i : I // i∈leafIndices g r}) : ∃ v, Leaf g (r i.val) v :=
    (mem_leafIndices g r i.val).mp i.property
  let chooseMid : {i : I // i∈leafIndices g r} → Fin n :=
    fun i => Classical.choose (hx i)
  have hl (i : {i : I // i∈leafIndices g r}) : Leaf g (r i.val) (chooseMid i) := Classical.choose_spec (hx i)
  have hU (i : {i : I // i∈leafIndices g r}) : U g r (chooseMid i) := by
    obtain ⟨hn, a, _,ha⟩ := leaf_yields_arm hr hmin hm (hl i)
    exact ⟨hn,r i.val,a,ha⟩
  let f : {i : I // i∈leafIndices g r} → {v : Fin n // U g r v} :=
    fun i => ⟨chooseMid i,hU i⟩
  have ha : ∀ i, Perfect g (some (r i)) := fun i => ⟨ms i,hm i⟩
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro i j he
    apply Subtype.ext
    by_contra hij
    have hmid : chooseMid i=chooseMid j := congrArg Subtype.val he
    have hj : Leaf g (r j.val) (chooseMid i) := by rw [hmid]; exact hl j
    exact distinct_leaf_mid hr hij (hl i) hj ha
  · intro v
    obtain ⟨i,hi⟩ := mid_yields_leaf hmin hm hno hind v.property
    let ii : {j : I // j∈leafIndices g r} :=
      ⟨i,(mem_leafIndices g r i).mpr ⟨v.val,hi⟩⟩
    refine ⟨ii,Subtype.ext ?_⟩
    exact (hi _).mp ((hl ii _).mpr rfl)



theorem leafMiddleEquiv_leaf {n : ℕ} (g : Graph n) (r : I→Fin n)
    (hr : Function.Injective r) (hmin : Minimal g (marks r))
    (ms : I→Fin n→Fin n) (hm : ∀ i, Matching g (some (r i)) (ms i))
    (hno : NoFreeK2 g r) (hind : IndependentU g r)
    (i : {i : I // i∈leafIndices g r}) :
    Leaf g (r i.val) ((leafMiddleEquiv g r hr hmin ms hm hno hind i).val) := by
  classical
  change Leaf g (r i.val) (Classical.choose ((mem_leafIndices g r i.val).mp i.property))
  exact Classical.choose_spec ((mem_leafIndices g r i.val).mp i.property)


section Core

/-- Every remaining edge is assigned exactly one of the previously
    selected matchings. In the arm-compressed core this follows from the
    endpoint degree/mark proof: double-color original edges have an arm end.
    The predicate itself is not an assumption of the final catalog theorem. -/
def SingleColor {n : ℕ} (g : Graph n) (ms : I → Fin n → Fin n) : Prop :=
  ∀ u v, g.adj u v = true → ∀ i j, ms i u=v → ms j u=v → i=j

/-- All edges in a single-colored minimal core are genuinely forced by
    their unique color. Hence every selected core matching is unique. -/
theorem core_matching_unique {n : ℕ} {g : Graph n} {q : I → Fin n}
    {ms : I → Fin n → Fin n}
    (hmin : Minimal g (marks q))
    (hm : ∀ i, Matching g (some (q i)) (ms i)) (hs : SingleColor g ms)
    (i : I) {m : Fin n → Fin n} (h : Matching g (some (q i)) m) :
    m=ms i := by
  funext v
  by_cases hd : some (q i)=some v
  · exact (h.1 v hd).trans ((hm i).1 v hd).symm
  · have he := ((hm i).2 v hd).2.2
    obtain ⟨j,hf⟩ := edge_forced hmin he
    have hji := hs v (ms i v) he j i (hf (ms j) (hm j)).1 rfl
    subst j
    exact (hf m h).1

/-- If two compressed marks coalesce, the core cannot contain any
    other vertex. This excludes exactly-two-equal, and proves that the
    all-equal branch is a single vertex without using Prop. 2.5. -/
theorem repeated_core_marks_singleton {n : ℕ} {g : Graph n} {q : I → Fin n}
    {ms : I → Fin n → Fin n}
    (hmin : Minimal g (marks q))
    (hm : ∀ i, Matching g (some (q i)) (ms i)) (hs : SingleColor g ms)
    {i j : I} (hij : i≠j) (hq : q i=q j) :
    ∀ v : Fin n, v=q i := by
  intro v
  by_contra hv
  have hd : some (q i)≠some v := fun h => hv (Option.some.inj h).symm
  have he := ((hm i).2 v hd).2.2
  have hmj : Matching g (some (q i)) (ms j) := by simpa [hq] using hm j
  have hh := core_matching_unique hmin hm hs i hmj
  exact hij (hs v (ms i v) he i j rfl (congrFun hh v))

theorem core_marks_dichotomy {n : ℕ} {g : Graph n} {q : I → Fin n}
    {ms : I → Fin n → Fin n}
    (hmin : Minimal g (marks q))
    (hm : ∀ i, Matching g (some (q i)) (ms i)) (hs : SingleColor g ms) :
    Function.Injective q ∨ n=1 := by
  by_cases h : Function.Injective q
  · exact Or.inl h
  · right
    have hn : ∃ i j, q i=q j ∧ i≠j := by
      by_contra! hh
      exact h (fun i j hij => hh i j hij)
    obtain ⟨i,j,hq,hij⟩ := hn
    have hv := repeated_core_marks_singleton hmin hm hs hij hq
    have hp : 0<n := Nat.zero_lt_of_lt (q i).isLt
    by_contra hne
    have h2 : 1<n := by omega
    have h0 := congrArg Fin.val (hv ⟨0,hp⟩)
    have h1 := congrArg Fin.val (hv ⟨1,h2⟩)
    simp only [Fin.val_mk] at h0 h1
    omega

/-- Exact parity via a finite lower/upper matching bijection. No solver
    or graph enumeration is used to exclude even core orders. -/
theorem singleton_deleted_odd_order {n : ℕ} {g : Graph n} {q : Fin n}
    {m : Fin n → Fin n} (hm : Matching g (some q) m) :
    ∃ k : ℕ, n = 2*k+1 := by
  classical
  let L := Finset.univ.filter (fun v : Fin n => v≠q ∧ v < m v)
  let H := Finset.univ.filter (fun v : Fin n => v≠q ∧ m v < v)
  have hL (v : Fin n) : v∈L ↔ v≠q ∧ v<m v := by simp [L]
  have hH (v : Fin n) : v∈H ↔ v≠q ∧ m v<v := by simp [H]
  have hret (v : Fin n) (hv : v≠q) : some q≠some v := fun h => hv (Option.some.inj h).symm
  have hmap : L.image m = H := by
    ext v
    constructor
    · intro hv
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨hu0,hu1⟩ := (hL u).mp hu
      have hh := hm.2 u (hret u hu0)
      apply (hH (m u)).mpr
      exact ⟨fun h => hh.1 (congrArg some h.symm), by simpa [hh.2.1] using hu1⟩
    · intro hv
      obtain ⟨hv0,hv1⟩ := (hH v).mp hv
      have hh := hm.2 v (hret v hv0)
      refine Finset.mem_image.mpr ⟨m v, (hL _).mpr ?_, hh.2.1⟩
      exact ⟨fun h => hh.1 (congrArg some h.symm), by simpa [hh.2.1] using hv1⟩
  have hinj : Set.InjOn m ↑L := by
    intro a ha b hb hab
    have ha' := (hm.2 a (hret a ((hL a).mp ha).1)).2.1
    have hb' := (hm.2 b (hret b ((hL b).mp hb).1)).2.1
    exact ha'.symm.trans ((congrArg m hab).trans hb')
  have hc : H.card=L.card := by
    rw [←hmap, Finset.card_image_of_injOn hinj]
  have hd : Disjoint L H := by
    apply Finset.disjoint_left.mpr
    intro v hvL hvH
    exact lt_asymm ((hL v).mp hvL).2 ((hH v).mp hvH).2
  have hu : L∪H = Finset.univ.erase q := by
    ext v
    simp only [Finset.mem_union,hL,hH,Finset.mem_erase,Finset.mem_univ,and_true]
    constructor
    · rintro (h | h)
      · exact h.1
      · exact h.1
    · intro hv
      rcases lt_or_gt_of_ne (matching_noFixed hm (hret v hv)).symm with hl | hh
      · exact Or.inl ⟨hv,hl⟩
      · exact Or.inr ⟨hv,hh⟩
  have hcard := congrArg Finset.card hu
  rw [Finset.card_union_of_disjoint hd, Finset.card_erase_of_mem (Finset.mem_univ q),
    Finset.card_univ, Fintype.card_fin] at hcard
  have hpos : 0<n := Nat.zero_lt_of_lt q.isLt
  exact ⟨L.card, by omega⟩

end Core

#print axioms edge_forced
#print axioms no_unmarked_leaf
#print axioms arm_other
#print axioms arm_own
#print axioms leaf_yields_arm
#print axioms distinct_leaf_mid
#print axioms mid_yields_leaf
#print axioms arm_attachment_retained
#print axioms double_color_nonmid_marked
#print axioms retained_edges_single_color
#print axioms leafMiddleEquiv
#print axioms leafMiddleEquiv_leaf
#print axioms core_matching_unique
#print axioms repeated_core_marks_singleton
#print axioms core_marks_dichotomy
#print axioms singleton_deleted_odd_order

end LovaszMin.BasisCatalog
