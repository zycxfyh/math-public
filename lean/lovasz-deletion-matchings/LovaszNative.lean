import LovaszFinite
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Card

namespace LovaszMin
noncomputable section
open Classical

/-- A symmetric selection of actual retained edges, every retained
vertex incident to exactly one selected edge. This is the usual
perfect-matching edge-set specification; it does not require a
choice of labels or enumerate possible graphs. -/
def NativePairing {V : Type*} (G : SimpleGraph V) (Z : Finset V)
    (R : V → V → Prop) : Prop :=
  (∀ u v, R u v → R v u) ∧
  (∀ u v, R u v → u ∉ Z ∧ v ∉ Z ∧ G.Adj u v) ∧
  (∀ u, u ∉ Z → ∃ v, R u v ∧ ∀ w, R u w → w = v)

def NativePerfect {V : Type*} (G : SimpleGraph V) (Z : Finset V) : Prop :=
  ∃ R, NativePairing G Z R

/-- Equivalent specification via a native simple graph containing
only selected edges, viewed as a spanning graph with deleted
vertices isolated. -/
def NativeMatchingGraph {V : Type*} (G : SimpleGraph V) (Z : Finset V) : Prop :=
  ∃ M : SimpleGraph V, M ≤ G ∧
    (∀ u v, M.Adj u v → u ∉ Z ∧ v ∉ Z) ∧
    (∀ u, u ∉ Z → ∃ v, M.Adj u v ∧ ∀ w, M.Adj u w → w = v)

theorem nativePerfect_iff_matchingGraph {V : Type*} (G : SimpleGraph V)
    (Z : Finset V) : NativePerfect G Z ↔ NativeMatchingGraph G Z := by
  constructor
  · rintro ⟨R,hR⟩
    let M : SimpleGraph V := {
      Adj := R
      symm := ⟨fun _ _ h => hR.1 _ _ h⟩
      loopless := ⟨fun u h => G.loopless.irrefl u (hR.2.1 u u h).2.2⟩ }
    exact ⟨M, (fun u v h => (hR.2.1 u v h).2.2),
      (fun u v h => ⟨(hR.2.1 u v h).1,(hR.2.1 u v h).2.1⟩),
      hR.2.2⟩
  · rintro ⟨M,hle,hdel,huniq⟩
    exact ⟨M.Adj, (fun _ _ h => h.symm),
      (fun u v h => ⟨(hdel u v h).1,(hdel u v h).2,hle h⟩), huniq⟩

def nativeRemove {V : Type*} (G : SimpleGraph V) (a b : V) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ ¬ ((u = a ∧ v = b) ∨ (u = b ∧ v = a))
  symm := by
    constructor
    intro u v h
    refine ⟨h.1.symm, ?_⟩
    rintro (⟨hv,hu⟩ | ⟨hv,hu⟩)
    · exact h.2 (Or.inr ⟨hu,hv⟩)
    · exact h.2 (Or.inl ⟨hu,hv⟩)
  loopless := ⟨fun u h => G.loopless.irrefl u h.1⟩

def NativeAdmissible {V : Type*} (G : SimpleGraph V) (Z : Fin 3 → Finset V) : Prop :=
  ∀ i, NativePerfect G (Z i)

def NativeMinimal {V : Type*} (G : SimpleGraph V) (Z : Fin 3 → Finset V) : Prop :=
  ∀ a b, G.Adj a b → ∃ i, ¬ NativePerfect (nativeRemove G a b) (Z i)

def NativeBipartite {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ c : V → Bool, ∀ u v, G.Adj u v → c u ≠ c v

/-- Number of adjacent vertices, equivalently the native degree. -/
def nativeDegree {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) : Nat :=
  (Finset.univ.filter (G.Adj v)).card

def NativeViolates {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  ∃ a b, a ≠ b ∧ 3 ≤ nativeDegree G a ∧ 3 ≤ nativeDegree G b

/-- Encode a graph using an arbitrary equivalence, not a designated
ordering of vertices or a permutation-invariance assumption. -/
def encode {V : Type*} {n : Nat} (e : V ≃ Fin n) (G : SimpleGraph V) : Graph n where
  adj u v := decide (G.Adj (e.symm u) (e.symm v))
  symm u v := by rw [G.adj_comm (e.symm u) (e.symm v)]
  loopless u := by simp

@[simp] theorem encode_adj {V : Type*} {n : Nat}
    (e : V ≃ Fin n) (G : SimpleGraph V) (u v : Fin n) :
    (encode e G).adj u v = true ↔ G.Adj (e.symm u) (e.symm v) := by
  simp [encode]

/-- Every finite deletion set of cardinal at most one is encoded by
none or one label, with exact membership on all vertices. -/
theorem smallDeletion {V : Type*} {n : Nat} (e : V ≃ Fin n)
    (Z : Finset V) (hZ : Z.card ≤ 1) :
    ∃ d : Option (Fin n), ∀ v, v ∈ Z ↔ d = some (e v) := by
  by_cases h : Z = ∅
  · exact ⟨none, fun v => by simp [h]⟩
  · obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr h
    refine ⟨some (e x), fun v => ?_⟩
    constructor
    · intro hv
      have he := Finset.card_le_one.mp hZ x hx v hv
      simp [he]
    · intro hv
      have he : e x = e v := Option.some.inj hv
      have he' : x = v := e.injective he
      simpa [← he'] using hx

theorem pairing_transport {V : Type*} {n : Nat} (e : V ≃ Fin n)
    (G : SimpleGraph V) (Z : Finset V) (d : Option (Fin n))
    (hd : ∀ v, v ∈ Z ↔ d = some (e v)) :
    NativePerfect G Z ↔ Perfect (encode e G) d := by
  rw [perfect_iff_pairing]
  have hmem (u : Fin n) : e.symm u ∈ Z ↔ d = some u := by simpa using hd (e.symm u)
  constructor
  · rintro ⟨R,hR⟩
    refine ⟨fun u v => R (e.symm u) (e.symm v), ?_, ?_, ?_⟩
    · intro u v h
      exact hR.1 _ _ h
    · intro u v h
      obtain ⟨hu,hv,he⟩ := hR.2.1 _ _ h
      exact ⟨fun h => hu ((hmem u).mpr h),fun h => hv ((hmem v).mpr h),
        (encode_adj e G u v).mpr he⟩
    · intro u hu
      obtain ⟨v,hv,huniq⟩ := hR.2.2 (e.symm u) (fun h => hu ((hmem u).mp h))
      refine ⟨e v, by simpa using hv, ?_⟩
      intro w hw
      exact e.symm.injective (by simpa using huniq (e.symm w) hw)
  · rintro ⟨R,hR⟩
    refine ⟨fun u v => R (e u) (e v), ?_, ?_, ?_⟩
    · intro u v h
      exact hR.1 _ _ h
    · intro u v h
      obtain ⟨hu,hv,he⟩ := hR.2.1 _ _ h
      exact ⟨fun h => hu ((hd u).mp h),fun h => hv ((hd v).mp h),
        by simpa using (encode_adj e G (e u) (e v)).mp he⟩
    · intro u hu
      obtain ⟨v,hv,huniq⟩ := hR.2.2 (e u) (fun h => hu ((hd u).mpr h))
      refine ⟨e.symm v, by simpa using hv, ?_⟩
      intro w hw
      exact e.injective (by simpa using huniq (e w) hw)

theorem graph_ext {n} (g h : Graph n) (he : ∀ u v, g.adj u v = h.adj u v) :
    g = h := by
  cases g with
  | mk ga gs gl =>
    cases h with
    | mk ha hs hl =>
      have hh : ga = ha := funext fun u => funext fun v => he u v
      cases hh
      rfl

theorem encode_remove {V : Type*} {n : Nat} (e : V ≃ Fin n)
    (G : SimpleGraph V) (a b : V) :
    encode e (nativeRemove G a b) = removeEdge (encode e G) (e a) (e b) := by
  apply graph_ext
  intro u v
  have hs (x : Fin n) (y : V) : e.symm x = y ↔ x = e y := by
    constructor
    · intro h
      simpa using congrArg e h
    · intro h
      simpa using congrArg e.symm h
  have hh : (encode e (nativeRemove G a b)).adj u v = true ↔
      (removeEdge (encode e G) (e a) (e b)).adj u v = true := by
    rw [encode_adj]
    simp [nativeRemove, removeEdge, encode, hs]
    by_cases h1 : u = e a <;> by_cases h2 : v = e b <;>
      by_cases h3 : u = e b <;> by_cases h4 : v = e a <;> simp [h1,h2,h3,h4]
  cases h1 : (encode e (nativeRemove G a b)).adj u v <;>
    cases h2 : (removeEdge (encode e G) (e a) (e b)).adj u v <;> simp_all

theorem minimal_transport {V : Type*} {n : Nat} (e : V ≃ Fin n)
    (G : SimpleGraph V) (Z : Fin 3 → Finset V) (ds : Fin 3 → Option (Fin n))
    (hd : ∀ i v, v ∈ Z i ↔ ds i = some (e v)) :
    NativeMinimal G Z ↔ Minimal (encode e G) ds := by
  constructor
  · intro h u v hu
    obtain ⟨i,hi⟩ := h (e.symm u) (e.symm v) ((encode_adj e G u v).mp hu)
    refine ⟨i, ?_⟩
    intro hp
    apply hi
    apply (pairing_transport e (nativeRemove G (e.symm u) (e.symm v)) (Z i) (ds i) (hd i)).mpr
    simpa [encode_remove] using hp
  · intro h u v hu
    obtain ⟨i,hi⟩ := h (e u) (e v) ((encode_adj e G _ _).mpr (by simpa using hu))
    refine ⟨i, ?_⟩
    intro hp
    apply hi
    rw [← encode_remove]
    exact (pairing_transport e (nativeRemove G u v) (Z i) (ds i) (hd i)).mp hp

theorem bipartite_transport {V : Type*} {n : Nat} (e : V ≃ Fin n)
    (G : SimpleGraph V) :
    NativeBipartite G ↔ Bipartite (encode e G) := by
  constructor
  · rintro ⟨c,h⟩
    exact ⟨fun u => c (e.symm u), fun u v hv => h _ _ ((encode_adj e G u v).mp hv)⟩
  · rintro ⟨c,h⟩
    exact ⟨fun u => c (e u), fun u v hv =>
      h _ _ ((encode_adj e G _ _).mpr (by simpa using hv))⟩

/-- Exact degree preservation, including isolated/deleted vertices.
The finite list enumerates each label precisely once. -/
theorem degree_transport {V : Type*} [Fintype V] {n : Nat} (e : V ≃ Fin n)
    (G : SimpleGraph V) (v : V) : degree (encode e G) (e v) = nativeDegree G v := by
  have hl : (List.finRange n).toFinset = (Finset.univ : Finset (Fin n)) := by
    ext x
    simp
  have hcount := (finRange_nodup n).card_eq_countP
    (P := fun u => G.Adj v (e.symm u))
  rw [hl] at hcount
  have hmap : (Finset.univ.filter (G.Adj v)).map e.toEmbedding =
      Finset.univ.filter (fun u => G.Adj v (e.symm u)) := by
    ext u
    constructor
    · intro hu
      obtain ⟨x,hx,he⟩ := Finset.mem_map.mp hu
      have hx' := (Finset.mem_filter.mp hx).2
      have hv : x = e.symm u := e.injective (by simpa using he)
      simpa [hv] using hx'
    · intro hu
      refine Finset.mem_map.mpr ⟨e.symm u, ?_, by simp⟩
      simpa using hu
  have hc := congrArg Finset.card hmap
  rw [Finset.card_map] at hc
  unfold degree nativeDegree
  rw [hc,hcount]
  simp [encode]

theorem violates_transport {V : Type*} [Fintype V] {n : Nat} (e : V ≃ Fin n)
    (G : SimpleGraph V) : NativeViolates G ↔ Violates (encode e G) := by
  constructor
  · rintro ⟨a,b,hab,ha,hb⟩
    exact ⟨e a,e b, fun q => hab (e.injective q), by simpa [degree_transport] using ha,
      by simpa [degree_transport] using hb⟩
  · rintro ⟨a,b,hab,ha,hb⟩
    refine ⟨e.symm a,e.symm b,fun q => hab (e.symm.injective q), ?_, ?_⟩
    · have h := degree_transport e G (e.symm a)
      simpa [← h] using ha
    · have h := degree_transport e G (e.symm b)
      simpa [← h] using hb

/-- The complete lower bound in standard finite-graph terms, with
all three deletion sets of size at most one (not assumed distinct,
not assumed nonempty). No bipartiteness assumption needed for exclusion. -/
theorem native_no_smaller {V : Type*} [Fintype V] (G : SimpleGraph V)
    (Z : Fin 3 → Finset V) (hZ : ∀ i, (Z i).card ≤ 1)
    (hn : Fintype.card V < 7) (ha : NativeAdmissible G Z)
    (hm : NativeMinimal G Z) : ¬ NativeViolates G := by
  let e := Fintype.equivFin V
  let ds : Fin 3 → Option (Fin (Fintype.card V)) :=
    fun i => Classical.choose (smallDeletion e (Z i) (hZ i))
  have hd : ∀ i v, v ∈ Z i ↔ ds i = some (e v) :=
    fun i => Classical.choose_spec (smallDeletion e (Z i) (hZ i))
  have hab : Admissible (encode e G) ds :=
    fun i => (pairing_transport e G (Z i) (ds i) (hd i)).mp (ha i)
  have hmb : Minimal (encode e G) ds := (minimal_transport e G Z ds hd).mp hm
  intro hv
  exact all_smaller_excluded hn _ _ hab hmb ((violates_transport e G).mp hv)

/-- Decode a checked finite graph back into Mathlib's native graph. -/
def decode {n : Nat} (g : Graph n) : SimpleGraph (Fin n) where
  Adj u v := g.adj u v = true
  symm := ⟨fun u v h => by simpa [g.symm u v] using h⟩
  loopless := ⟨fun u h => by simp [g.loopless] at h⟩

theorem encode_decode {n} (g : Graph n) :
    encode (Equiv.refl (Fin n)) (decode g) = g := by
  apply graph_ext
  intro u v
  cases h : g.adj u v <;> simp [encode,decode,h]

def nativeMarks (i : Fin 3) : Finset (Fin 7) :=
  match marks i with
  | none => ∅
  | some x => {x}

theorem nativeMarks_card (i : Fin 3) : (nativeMarks i).card ≤ 1 := by
  unfold nativeMarks
  cases marks i <;> simp

theorem nativeMarks_mem (i : Fin 3) (v : Fin 7) :
    v ∈ nativeMarks i ↔ marks i = some ((Equiv.refl (Fin 7)) v) := by
  unfold nativeMarks
  cases marks i <;> simp [eq_comm]

theorem native_seven :
    ∃ (G : SimpleGraph (Fin 7)) (Z : Fin 3 → Finset (Fin 7)),
      (∀ i, (Z i).card ≤ 1) ∧ NativeAdmissible G Z ∧ NativeMinimal G Z ∧
      ¬ NativeBipartite G ∧ NativeViolates G := by
  let e := Equiv.refl (Fin 7)
  let G := decode g7
  have he : encode e G = g7 := encode_decode g7
  refine ⟨G,nativeMarks,nativeMarks_card,?_,?_,?_,?_⟩
  · intro i
    apply (pairing_transport e G (nativeMarks i) (marks i) (nativeMarks_mem i)).mpr
    rw [he]
    exact g7_admissible i
  · apply (minimal_transport e G nativeMarks marks nativeMarks_mem).mpr
    simpa [he] using g7_minimal
  · intro h
    have hh := (bipartite_transport e G).mp h
    rw [he] at hh
    exact g7_nonbipartite hh
  · apply (violates_transport e G).mpr
    simpa [he] using g7_violates

#print axioms nativePerfect_iff_matchingGraph
#print axioms smallDeletion
#print axioms pairing_transport
#print axioms degree_transport
#print axioms native_no_smaller
#print axioms native_seven

end
end LovaszMin
