import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod

/-! Q810 (Harviainen–Parviainen–Sharma), literal unordered separation-query distance.
A retained set T is the complement of the conditioning set in the source. -/
namespace Q810
open SimpleGraph
variable {V : Type*} [LinearOrder V]

abbrev Query (V : Type*) [LinearOrder V] :=
  {q : V × V × Finset V // q.1 < q.2.1 ∧ q.1 ∈ q.2.2 ∧ q.2.1 ∈ q.2.2}

namespace Query
def left (q : Query V) : V := q.val.1
def right (q : Query V) : V := q.val.2.1
def kept (q : Query V) : Finset V := q.val.2.2
theorem ordered (q : Query V) : q.left < q.right := q.property.1
theorem left_mem (q : Query V) : q.left ∈ q.kept := q.property.2.1
theorem right_mem (q : Query V) : q.right ∈ q.kept := q.property.2.2

def endpoints (u v : V) (h : u < v) (T : Finset V) : Query V :=
  ⟨(u, v, insert u (insert v T)), h, by simp, by simp⟩

@[simp] theorem endpoints_left (u v : V) (h : u < v) (T : Finset V) :
    (endpoints u v h T).left = u := rfl
@[simp] theorem endpoints_right (u v : V) (h : u < v) (T : Finset V) :
    (endpoints u v h T).right = v := rfl
@[simp] theorem endpoints_kept (u v : V) (h : u < v) (T : Finset V) :
    (endpoints u v h T).kept = insert u (insert v T) := rfl
end Query

def connected (G : SimpleGraph V) (q : Query V) : Prop :=
  (G.induce (q.kept : Set V)).Reachable
    ⟨q.left, q.left_mem⟩ ⟨q.right, q.right_mem⟩

theorem connected_mono {G H : SimpleGraph V} (h : G ≤ H) (q : Query V) :
    connected G q → connected H q := by
  intro hc
  have hs : G.induce (q.kept : Set V) ≤ H.induce (q.kept : Set V) := by
    intro a b hab
    exact h hab
  exact SimpleGraph.Reachable.mono hs hc

theorem connected_lift (G : SimpleGraph V) (q : Query V) :
    connected G q → G.Reachable q.left q.right := by
  intro hc
  let f : G.induce (q.kept : Set V) →g G :=
    { toFun := Subtype.val
      map_rel' := fun h => h }
  exact SimpleGraph.Reachable.map f hc

theorem adjacent_connected (G : SimpleGraph V) (q : Query V)
    (h : G.Adj q.left q.right) : connected G q := by
  exact SimpleGraph.Adj.reachable (G := G.induce (q.kept : Set V)) h

theorem connected_iff_adj_of_two (G : SimpleGraph V) (q : Query V)
    (hT : ∀ w ∈ q.kept, w = q.left ∨ w = q.right) :
    connected G q ↔ G.Adj q.left q.right := by
  refine ⟨?_, adjacent_connected G q⟩
  intro hc
  let a : (q.kept : Set V) := ⟨q.left, q.left_mem⟩
  let b : (q.kept : Set V) := ⟨q.right, q.right_mem⟩
  have hab : a ≠ b := fun he => q.ordered.ne (congrArg Subtype.val he)
  have hr : (G.induce (q.kept : Set V)).Reachable a b := hc
  obtain ⟨z, hz⟩ := hr.nonempty_neighborSet_left hab
  have hza : G.Adj q.left z.val := hz
  rcases hT z.val z.property with he | he
  · exact False.elim (hza.ne he.symm)
  · simpa only [he] using hza

theorem connected_pair (G : SimpleGraph V) (u v : V) (h : u < v) :
    connected G (Query.endpoints u v h ∅) ↔ G.Adj u v := by
  have ht : ∀ w ∈ (Query.endpoints u v h ∅).kept,
      w = (Query.endpoints u v h ∅).left ∨ w = (Query.endpoints u v h ∅).right := by
    simp
  exact connected_iff_adj_of_two G _ ht

variable [Fintype V]

noncomputable def mismatches (G H : SimpleGraph V) : Finset (Query V) := by
  classical
  exact Finset.univ.filter (fun q => ¬ (connected G q ↔ connected H q))

noncomputable def distance (G H : SimpleGraph V) : Nat := (mismatches G H).card

@[simp] theorem mem_mismatches (G H : SimpleGraph V) (q : Query V) :
    q ∈ mismatches G H ↔ ¬ (connected G q ↔ connected H q) := by
  classical
  simp [mismatches]

theorem distance_mono_middle {G H K : SimpleGraph V} (hKH : K ≤ H) (hHG : H ≤ G) :
    distance G H ≤ distance G K := by
  unfold distance
  apply Finset.card_le_card
  intro q hq
  rw [mem_mismatches] at hq ⊢
  intro he
  apply hq
  exact ⟨fun hg => connected_mono hKH q (he.mp hg),
    fun hh => connected_mono hHG q hh⟩

theorem distance_pos_of_ne {G H : SimpleGraph V} (hne : G ≠ H) :
    0 < distance G H := by
  classical
  by_contra hp
  have hz : distance G H = 0 := Nat.eq_zero_of_not_pos hp
  have hm : mismatches G H = ∅ := Finset.card_eq_zero.mp hz
  have hall : ∀ q : Query V, connected G q ↔ connected H q := by
    intro q
    by_contra h
    have hmem := (mem_mismatches G H q).mpr h
    rw [hm] at hmem
    exact Finset.notMem_empty _ hmem
  apply hne
  ext u v
  rcases lt_trichotomy u v with h | he | h
  · exact (connected_pair G u v h).symm.trans
      ((hall (Query.endpoints u v h ∅)).trans (connected_pair H u v h))
  · subst v
    simp
  · have hr : G.Adj v u ↔ H.Adj v u :=
      (connected_pair G v u h).symm.trans
        ((hall (Query.endpoints v u h ∅)).trans (connected_pair H v u h))
    exact ⟨fun ha => (hr.mp ha.symm).symm, fun ha => (hr.mpr ha.symm).symm⟩

/-- A proper edge-subgraph cannot beat every individual deleted edge. -/
theorem deletion_lower {G H : SimpleGraph V} (hHG : H ≤ G) (hne : H ≠ G) :
    ∃ u v : V, G.Adj u v ∧ ¬ H.Adj u v ∧
      distance G (G \ SimpleGraph.edge u v) ≤ distance G H := by
  classical
  have hex : ∃ u v : V, G.Adj u v ∧ ¬ H.Adj u v := by
    by_contra hn
    apply hne
    apply le_antisymm hHG
    intro u v ha
    by_contra hb
    exact hn ⟨u, v, ha, hb⟩
  obtain ⟨u, v, hu, hv⟩ := hex
  refine ⟨u, v, hu, hv, distance_mono_middle ?_ ?_⟩
  · intro x y hxy
    refine (SimpleGraph.sdiff_adj G (SimpleGraph.edge u v) x y).mpr
      ⟨hHG hxy, ?_⟩
    intro he
    rcases ((SimpleGraph.edge_adj u v x y).mp he).1 with ⟨e1,e2⟩ | ⟨e1,e2⟩
    · exact hv (e1 ▸ e2 ▸ hxy)
    · exact hv (e2 ▸ e1 ▸ hxy.symm)
  · intro x y hxy
    exact ((SimpleGraph.sdiff_adj G (SimpleGraph.edge u v) x y).mp hxy).1

end Q810
