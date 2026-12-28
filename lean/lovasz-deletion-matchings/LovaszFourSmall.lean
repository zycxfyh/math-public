import LovaszFourBounds
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.ByContra

/- Independent structural proof for the original r=1,t=4 inequality
   on at most six vertices. This candidate has not yet been compiled.
   No graph enumeration, SAT solver, LRAT certificate or external fact.
   The only closed computations are the standard three 1-factors on
   four labels and trivial finite-degree control graphs. -/
namespace LovaszMin.FourSmall

/-- The three edge-disjoint 1-factors of the complete graph on four
labels: 01|23, 02|13, 03|12. -/
def oneFactor4 (i : Fin 3) (v : Fin 4) : Fin 4 :=
  if i = 0 then
    if v = 0 then 1 else if v = 1 then 0 else if v = 2 then 3 else 2
  else if i = 1 then
    if v = 0 then 2 else if v = 2 then 0 else if v = 1 then 3 else 1
  else
    if v = 0 then 3 else if v = 3 then 0 else if v = 1 then 2 else 1

/-- Rotate labels so that p is zero; transport the four retained
labels 1..4 onto Fin 4, apply the standard factor, and rotate back.
The deleted label is fixed. The arithmetic is ordinary Nat mod 5;
no assumption on the original name of p. -/
def oneFactor5 (p : Fin 5) (i : Fin 3) (v : Fin 5) : Fin 5 :=
  let x : Fin 5 := ⟨(v.val + 5 - p.val) % 5, Nat.mod_lt _ (by decide)⟩
  if h : x.val = 0 then p
  else
    have hx := x.isLt
    let y := oneFactor4 i ⟨x.val - 1, by omega⟩
    ⟨(y.val + 1 + p.val) % 5, Nat.mod_lt _ (by decide)⟩

theorem factor5_fixed :
    ∀ (p : Fin 5) (i : Fin 3), oneFactor5 p i p = p := by decide +kernel

theorem factor5_involutive :
    ∀ (p : Fin 5) (i : Fin 3) (v : Fin 5),
      oneFactor5 p i (oneFactor5 p i v) = v := by decide +kernel

theorem factor5_retained :
    ∀ (p : Fin 5) (i : Fin 3) (v : Fin 5), v ≠ p →
      oneFactor5 p i v ≠ p ∧ oneFactor5 p i v ≠ v := by decide +kernel

theorem factor5_distinct :
    ∀ (p : Fin 5) (i j : Fin 3) (v : Fin 5), i ≠ j → v ≠ p →
      oneFactor5 p i v ≠ oneFactor5 p j v := by decide +kernel

set_option maxHeartbeats 800000 in
/-- Every edge of one factor intersects every edge of another.
This is a 4-label combinatorial identity checked for all rotations;
it is not a search over graphs. -/
theorem factor5_intersect :
    ∀ (p : Fin 5) (i j : Fin 3) (u v : Fin 5),
      i ≠ j → u ≠ p → v ≠ p →
      u = v ∨ u = oneFactor5 p j v ∨ oneFactor5 p i u = v ∨
        oneFactor5 p i u = oneFactor5 p j v := by decide +kernel

/-- Reuse the already verified native graph degree transport, rather
than introducing a competing graph/cardinality definition. -/
theorem degree_eq_filter_card {n : Nat} (g : Graph n) (u : Fin n) :
    degree g u = (Finset.univ.filter (fun v => g.adj u v = true)).card := by
  have hu : (List.finRange n).toFinset = (Finset.univ : Finset (Fin n)) := by
    ext v
    simp
  have h := (finRange_nodup n).card_eq_countP (P := fun v => g.adj u v = true)
  rw [hu] at h
  simpa [degree] using h.symm

/-- A graph of order five and minimum degree at least three has
complement maximum degree at most one. Explicitly, it cannot have
two distinct missing nonloop neighbors at any vertex. -/
theorem five_missing_neighbor_unique (g : Graph 5)
    (hdeg : ∀ u, 3 ≤ degree g u) (u v w : Fin 5)
    (hv : v ≠ u) (hw : w ≠ u)
    (h1 : g.adj u v = false) (h2 : g.adj u w = false) : v = w := by
  classical
  by_contra hvw
  let T : Finset (Fin 5) := {u,v,w}
  have hT : T.card = 3 := by simp [T, hv.symm, hw.symm, hvw]
  have hs : (Finset.univ.filter (fun x => g.adj u x = true)) ⊆
      Finset.univ \ T := by
    intro x hx
    have ha := (Finset.mem_filter.mp hx).2
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, ?_⟩
    intro hxT
    have hh : x = u ∨ x = v ∨ x = w := by simpa [T] using hxT
    rcases hh with rfl | rfl | rfl
    · rw [g.loopless] at ha
      contradiction
    · rw [h1] at ha
      contradiction
    · rw [h2] at ha
      contradiction
  have hcard := Finset.card_le_card hs
  rw [Finset.card_univ_sdiff, hT] at hcard
  simp only [Fintype.card_fin] at hcard
  have hd := hdeg u
  rw [degree_eq_filter_card] at hd
  omega

def GoodFactor (g : Graph 5) (p : Fin 5) (i : Fin 3) : Prop :=
  ∀ v : Fin 5, v ≠ p → g.adj v (oneFactor5 p i v) = true

def BadAt (g : Graph 5) (p : Fin 5) (i : Fin 3) (u : Fin 5) : Prop :=
  u ≠ p ∧ g.adj u (oneFactor5 p i u) = false

theorem goodFactor_matching (g : Graph 5) (p : Fin 5) (i : Fin 3)
    (hg : GoodFactor g p i) : Matching g (some p) (oneFactor5 p i) := by
  constructor
  · intro v hv
    have he : p = v := Option.some.inj hv
    subst v
    exact factor5_fixed p i
  · intro v hv
    have hp : v ≠ p := by
      intro he
      subst v
      exact hv rfl
    have hret := factor5_retained p i v hp
    refine ⟨?_, factor5_involutive p i v, hg v hp⟩
    intro he
    exact hret.1 (Option.some.inj he).symm

private theorem badFactor_has_missing (g : Graph 5) (p : Fin 5) (i : Fin 3)
    (hi : ¬ GoodFactor g p i) : ∃ u, BadAt g p i u := by
  classical
  by_contra hn
  apply hi
  intro u hu
  cases h : g.adj u (oneFactor5 p i u)
  · exact False.elim (hn ⟨u,hu,h⟩)
  · rfl

private theorem badAt_flip {g : Graph 5} {p : Fin 5} {i : Fin 3}
    {u : Fin 5} (h : BadAt g p i u) : BadAt g p i (oneFactor5 p i u) := by
  refine ⟨(factor5_retained p i u h.1).1, ?_⟩
  change g.adj (oneFactor5 p i u) (oneFactor5 p i (oneFactor5 p i u)) = false
  rw [factor5_involutive, g.symm (oneFactor5 p i u) u]
  exact h.2

/-- Missing edges from different 1-factors would intersect, giving
two distinct missing neighbors at the intersection. Hence at most
one of the three factors can be bad. -/
theorem badFactors_unique (g : Graph 5) (hdeg : ∀ u, 3 ≤ degree g u)
    (p : Fin 5) (i j : Fin 3)
    (hi : ¬ GoodFactor g p i) (hj : ¬ GoodFactor g p j) : i = j := by
  classical
  by_contra hij
  obtain ⟨u,hu⟩ := badFactor_has_missing g p i hi
  obtain ⟨v,hv⟩ := badFactor_has_missing g p j hj
  have hu' := badAt_flip hu
  have hv' := badAt_flip hv
  have hmeet : ∃ w, BadAt g p i w ∧ BadAt g p j w := by
    rcases factor5_intersect p i j u v hij hu.1 hv.1 with he | he | he | he
    · exact ⟨u,hu,by simpa [he] using hv⟩
    · exact ⟨u,hu,by simpa [he] using hv'⟩
    · exact ⟨oneFactor5 p i u,hu',by simpa [he] using hv⟩
    · exact ⟨oneFactor5 p i u,hu',by simpa [he] using hv'⟩
  obtain ⟨w,hw,hw'⟩ := hmeet
  have heq := five_missing_neighbor_unique g hdeg w
    (oneFactor5 p i w) (oneFactor5 p j w)
    (factor5_retained p i w hw.1).2 (factor5_retained p j w hw'.1).2
    hw.2 hw'.2
  exact factor5_distinct p i j w hij hw.1 heq

theorem two_goodFactors (g : Graph 5) (hdeg : ∀ u, 3 ≤ degree g u)
    (p : Fin 5) : ∃ i j : Fin 3, i ≠ j ∧ GoodFactor g p i ∧ GoodFactor g p j := by
  classical
  by_cases h0 : GoodFactor g p 0
  · by_cases h1 : GoodFactor g p 1
    · exact ⟨0,1,by decide,h0,h1⟩
    · have h2 : GoodFactor g p 2 := by
        by_contra hn
        exact (by decide : (1 : Fin 3) ≠ 2) (badFactors_unique g hdeg p 1 2 h1 hn)
      exact ⟨0,2,by decide,h0,h2⟩
  · have h1 : GoodFactor g p 1 := by
      by_contra hn
      exact (by decide : (0 : Fin 3) ≠ 1) (badFactors_unique g hdeg p 0 1 h0 hn)
    have h2 : GoodFactor g p 2 := by
      by_contra hn
      exact (by decide : (0 : Fin 3) ≠ 2) (badFactors_unique g hdeg p 0 2 h0 hn)
    exact ⟨1,2,by decide,h1,h2⟩

/-- The two good factors have disjoint edge sets. Whatever edge is
removed, one factor survives; this uses the existing verified
matching_survives theorem, not a substitute matching predicate. -/
theorem five_removed_perfect (g : Graph 5) (hdeg : ∀ u, 3 ≤ degree g u)
    (p a b : Fin 5) (hab : a ≠ b) : Perfect (removeEdge g a b) (some p) := by
  classical
  obtain ⟨i,j,hij,hi,hj⟩ := two_goodFactors g hdeg p
  have hmi := goodFactor_matching g p i hi
  have hmj := goodFactor_matching g p j hj
  by_cases hf : oneFactor5 p i a = b
  · have hap : a ≠ p := by
      intro he
      subst a
      exact hab ((factor5_fixed p i).symm.trans hf)
    have hja : oneFactor5 p j a ≠ b := by
      intro he
      exact factor5_distinct p i j a hij hap (hf.trans he.symm)
    have hjb : oneFactor5 p j b ≠ a := by
      intro he
      have h := factor5_involutive p j b
      rw [he] at h
      exact hja h
    exact ⟨oneFactor5 p j,matching_survives hmj hja hjb⟩
  · have hib : oneFactor5 p i b ≠ a := by
      intro he
      have h := factor5_involutive p i b
      rw [he] at h
      exact hf h
    exact ⟨oneFactor5 p i,matching_survives hmi hf hib⟩

/-- No 5-vertex graph with all degrees at least three can be
edge-minimal for ANY list of admissible singleton/empty deletions,
including repetitions. At odd order the empty test is impossible. -/
theorem five_min_degree_not_minimal {t : Nat} (g : Graph 5)
    (ds : Fin t → Option (Fin 5)) (ha : AdmissibleT g ds)
    (hm : MinimalT g ds) (hdeg : ∀ u, 3 ≤ degree g u) : False := by
  classical
  have hpos : 0 < (Finset.univ.filter (fun v =>
      g.adj (0 : Fin 5) v = true)).card := by
    rw [← degree_eq_filter_card]
    have hh := hdeg 0
    omega
  obtain ⟨b,hb⟩ := Finset.card_pos.mp hpos
  have hab := (Finset.mem_filter.mp hb).2
  have hne : (0 : Fin 5) ≠ b := by
    intro he
    rw [← he,g.loopless] at hab
    contradiction
  obtain ⟨i,hi⟩ := hm 0 b hab
  cases hd : ds i with
  | none =>
    have hp : Perfect g none := by simpa [hd] using ha i
    have he := matching_none_even hp
    omega
  | some p =>
    exact hi (by simpa [hd] using five_removed_perfect g hdeg p 0 b hne)

/-- On even order all admissible tests must be empty. Reuse one
perfect matching for every test; chosen-matchings cover every edge. -/
theorem even_order_degree_le_one {n : Nat} (g : Graph n)
    (ds : Fin 4 → Option (Fin n)) (heven : n % 2 = 0)
    (ha : AdmissibleT g ds) (hm : MinimalT g ds) (a : Fin n) :
    degree g a ≤ 1 := by
  classical
  have hnone (i : Fin 4) : ds i = none := by
    cases hd : ds i with
    | none => rfl
    | some p =>
      have hp : Perfect g (some p) := by simpa [hd] using ha i
      have hh := matching_singleton_odd p hp
      omega
  obtain ⟨m,hm0⟩ := ha 0
  have hms (i : Fin 4) : Matching g (ds i) m := by
    simpa only [hnone i,hnone 0] using hm0
  have hs : (Finset.univ.filter (fun b => g.adj a b = true)) ⊆
      ({m a} : Finset (Fin n)) := by
    intro b hb
    obtain ⟨i,hi⟩ := matched_partner_coverT hm (fun _ => m) hms a b
      (Finset.mem_filter.mp hb).2
    exact Finset.mem_singleton.mpr hi.symm
  have h := Finset.card_le_card hs
  rw [degree_eq_filter_card]
  simpa using h

/-- The original t=4 degree bound is four. This excludes all labeled
graphs of order <= 6, allowing arbitrary (including repeated or empty)
deletion tests. It is stronger than the nonbipartite-only exclusion. -/
theorem four_at_most_six (n : Nat) (g : Graph n)
    (ds : Fin 4 → Option (Fin n)) (hn : n ≤ 6)
    (ha : AdmissibleT g ds) (hm : MinimalT g ds) :
    (Finset.univ.filter (fun v => 3 ≤ degree g v)).card ≤ 4 := by
  classical
  have hc := Finset.card_le_univ (Finset.univ.filter (fun v => 3 ≤ degree g v))
  simp only [Fintype.card_fin] at hc
  by_cases hsmall : n ≤ 4
  · omega
  have hn' : n = 5 ∨ n = 6 := by omega
  rcases hn' with rfl | rfl
  · by_contra hn5
    have hcard : (Finset.univ.filter (fun v => 3 ≤ degree g v)).card =
        Fintype.card (Fin 5) := by
      simp only [Fintype.card_fin]
      omega
    have hS := Finset.eq_univ_of_card
      (Finset.univ.filter (fun v => 3 ≤ degree g v)) hcard
    have hdeg (v : Fin 5) : 3 ≤ degree g v := by
      have hv : v ∈ Finset.univ.filter (fun w => 3 ≤ degree g w) := by
        rw [hS]
        exact Finset.mem_univ v
      exact (Finset.mem_filter.mp hv).2
    exact five_min_degree_not_minimal g ds ha hm hdeg
  · have heng (v : Fin 6) : degree g v ≤ 1 :=
      even_order_degree_le_one g ds (by decide) ha hm v
    have hz : (Finset.univ.filter (fun v => 3 ≤ degree g v)) = ∅ := by
      ext v
      have hnv : ¬ 3 ≤ degree g v := by
        have hh := heng v
        omega
      simp [hnv]
    simp [hz]

noncomputable section
open Classical

/-- Original Mathlib graph and matching predicates, with arbitrary
finite vertex type, no graph-order encoding assumption, and no
distinct/nonempty restriction on the four original deletion sets. -/
theorem matching_at_most_six_count {V : Type*} [Fintype V]
    (G : SimpleGraph V) (Z : Fin 4 → Finset V)
    (hn : Fintype.card V ≤ 6) (hZ : ∀ i, (Z i).card ≤ 1)
    (ha : ∀ i, ∃ M : G.Subgraph, M.verts = (↑(Z i) : Set V)ᶜ ∧ M.IsMatching)
    (hm : ∀ a b, G.Adj a b → ∃ i,
      ¬ ∃ M : (nativeRemove G a b).Subgraph,
        M.verts = (↑(Z i) : Set V)ᶜ ∧ M.IsMatching) :
    (Finset.univ.filter (fun v => 3 ≤ G.degree v)).card ≤ 4 := by
  classical
  let e := Fintype.equivFin V
  let ds : Fin 4 → Option (Fin (Fintype.card V)) := fun i =>
    Classical.choose (smallDeletion e (Z i) (hZ i))
  have hd : ∀ i v, v ∈ Z i ↔ ds i = some (e v) :=
    fun i => Classical.choose_spec (smallDeletion e (Z i) (hZ i))
  have hag : AdmissibleT (encode e G) ds := by
    intro i
    exact (pairing_transport e G (Z i) (ds i) (hd i)).mp
      ((nativePerfect_iff_subgraphMatching G (Z i)).mpr (ha i))
  have hmg : MinimalT (encode e G) ds := by
    intro u v he
    obtain ⟨i,hi⟩ := hm (e.symm u) (e.symm v) ((encode_adj e G u v).mp he)
    refine ⟨i,?_⟩
    intro hp
    apply hi
    apply (nativePerfect_iff_subgraphMatching _ _).mp
    apply (pairing_transport e (nativeRemove G (e.symm u) (e.symm v))
      (Z i) (ds i) (hd i)).mpr
    simpa [encode_remove] using hp
  have hs := four_at_most_six (Fintype.card V) (encode e G) ds hn hag hmg
  let X : Finset V := Finset.univ.filter (fun v => 3 ≤ G.degree v)
  let Y : Finset (Fin (Fintype.card V)) :=
    Finset.univ.filter (fun w => 3 ≤ degree (encode e G) w)
  have hdegree (v : V) : degree (encode e G) (e v) = G.degree v := by
    simpa [nativeDegree_eq_mathlib] using degree_transport e G v
  have hmap : X.map e.toEmbedding = Y := by
    ext w
    constructor
    · intro hw
      obtain ⟨v,hv,he⟩ := Finset.mem_map.mp hw
      have hv' : 3 ≤ G.degree v := (Finset.mem_filter.mp hv).2
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      have he' : e v = w := he
      change 3 ≤ degree (encode e G) w
      rw [← he',hdegree v]
      exact hv'
    · intro hw
      have hw' : 3 ≤ degree (encode e G) w := (Finset.mem_filter.mp hw).2
      have hv' : 3 ≤ G.degree (e.symm w) := by
        have hh := hdegree (e.symm w)
        rw [e.apply_symm_apply] at hh
        rw [← hh]
        exact hw'
      exact Finset.mem_map.mpr ⟨e.symm w,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv'⟩,e.apply_symm_apply w⟩
  have hc : X.card = Y.card := by
    have hh := congrArg Finset.card hmap
    simpa only [Finset.card_map] using hh
  change X.card ≤ 4
  rw [hc]
  exact hs

end

/- Negative and positive controls: K5 minus two disjoint edges.
When p=4, factor 0 uses both absent edges; factors 1 and 2 survive.
Every vertex has degree at least three. This graph is admissible for
four repeated copies of {4}, but is NOT edge-minimal. -/
def controlAdj (u v : Fin 5) : Bool :=
  decide (u ≠ v ∧ ¬ ((u=0 ∧ v=1) ∨ (u=1 ∧ v=0) ∨
    (u=2 ∧ v=3) ∨ (u=3 ∧ v=2)))

def controlGraph : Graph 5 :=
  ⟨controlAdj,by decide +kernel,by decide +kernel⟩

theorem control_first_bad : ¬ GoodFactor controlGraph 4 0 := by
  intro h
  have hh := h 0 (by decide)
  have hf : controlGraph.adj 0 (oneFactor5 4 0 0) = false := by decide +kernel
  rw [hf] at hh
  contradiction

theorem control_other_factors_good :
    GoodFactor controlGraph 4 1 ∧ GoodFactor controlGraph 4 2 := by
  unfold GoodFactor
  constructor <;> decide +kernel

theorem control_repeated_admissible :
    AdmissibleT controlGraph (fun _ : Fin 4 => some 4) := by
  intro i
  exact ⟨oneFactor5 4 1,goodFactor_matching controlGraph 4 1 control_other_factors_good.1⟩

theorem control_repeated_not_minimal :
    ¬ MinimalT controlGraph (fun _ : Fin 4 => some 4) := by
  intro h
  exact five_min_degree_not_minimal controlGraph _ control_repeated_admissible h
    (by decide +kernel)

theorem control_empty_test_impossible :
    ¬ AdmissibleT controlGraph (fun _ : Fin 4 => none) := by
  intro ha
  have hp : Perfect controlGraph none := ha 0
  have hh := matching_none_even hp
  omega

-- The independent original-meaning upper-bound witness remains in
-- LovaszFourWitness; this theorem's conclusion is NOT minimality at 13.
#check matching_thirteen_count
#print axioms matching_thirteen_count
#print axioms factor5_intersect
#print axioms five_missing_neighbor_unique
#print axioms five_removed_perfect
#print axioms even_order_degree_le_one
#print axioms matching_at_most_six_count
#print axioms control_first_bad
#print axioms control_other_factors_good
#print axioms control_repeated_admissible
#print axioms control_repeated_not_minimal
#print axioms control_empty_test_impossible

end LovaszMin.FourSmall
