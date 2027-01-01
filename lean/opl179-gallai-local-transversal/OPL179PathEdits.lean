import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Nodup
import Init.Omega

namespace OPL179

variable {V : Type*} (G : SimpleGraph V)

/-- A nonempty simple path, using its ordered vertices. -/
def PathList (p : List V) : Prop :=
  p ≠ [] ∧ p.Nodup ∧ p.IsChain G.Adj

def Longest (p : List V) : Prop :=
  PathList G p ∧ ∀ q, PathList G q → q.length ≤ p.length

def GallaiVertex (u : V) : Prop :=
  ∀ p, Longest G p → u ∈ p

def CoSimplicial (u : V) : Prop :=
  ∀ x y, ¬G.Adj u x → ¬G.Adj u y → ¬G.Adj x y

theorem edge_path {u v : V} (h : G.Adj u v) : PathList G [u,v] := by
  refine ⟨by simp, ?_, List.isChain_pair.mpr h⟩
  simp [G.ne_of_adj h]

theorem longest_two {p : List V} (hp : Longest G p)
    {u v : V} (h : G.Adj u v) : 2 ≤ p.length :=
  hp.2 [u,v] (edge_path G h)

theorem prepend_path {a x : V} {r : List V}
    (hp : PathList G (x::r)) (ha : a ∉ x::r) (h : G.Adj a x) :
    PathList G (a::x::r) :=
  ⟨by simp, List.nodup_cons.mpr ⟨ha,hp.2.1⟩,
    List.isChain_cons_cons.mpr ⟨h,hp.2.2⟩⟩

theorem omit_head {u x : V} {r : List V}
    (hp : Longest G (x::r)) (hu : u ∉ x::r) : ¬G.Adj u x := by
  intro h
  have hlen := hp.2 (u::x::r) (prepend_path G hp.1 hu h)
  simp at hlen <;> omega

theorem omit_last {u : V} {p : List V} (hp : Longest G p) (hu : u ∉ p) :
    ∀ x ∈ p.getLast?, ¬G.Adj u x := by
  intro x hx h
  have hnd : (p ++ [u]).Nodup := List.nodup_middle.mpr (by
    simpa using (List.nodup_cons.mpr ⟨hu,hp.1.2.1⟩ : (u::p).Nodup))
  have hc : (p ++ [u]).IsChain G.Adj := by
    refine List.isChain_append.mpr ⟨hp.1.2.2,List.isChain_singleton u,?_⟩
    intro y hy z hz
    have hyx : y = x := Option.mem_unique hy hx
    have hz' : z ∈ some u := by simpa using hz
    have hzu : z = u := Option.mem_unique hz' (Option.mem_some_self u)
    rw [hyx,hzu]
    exact G.adj_symm h
  have hlen := hp.2 (p ++ [u]) ⟨by simp,hnd,hc⟩
  simp at hlen <;> omega

theorem omit_pair {u a b : V} {l r : List V}
    (hp : Longest G (l ++ a::b::r)) (hu : u ∉ l ++ a::b::r) :
    ¬(G.Adj u a ∧ G.Adj u b) := by
  rintro ⟨ha,hb⟩
  have hnd₀ : (u :: (l ++ a::b::r)).Nodup :=
    List.nodup_cons.mpr ⟨hu,hp.1.2.1⟩
  have hnd₁ : ((l ++ [a]) ++ u::b::r).Nodup :=
    List.nodup_middle.mpr (by simpa [List.append_assoc] using hnd₀)
  have hnd : (l ++ a::u::b::r).Nodup := by
    simpa [List.append_assoc] using hnd₁
  have hc := List.isChain_append_cons_cons.mp hp.1.2.2
  have hc' : (l ++ a::u::b::r).IsChain G.Adj :=
    List.isChain_append_cons_cons.mpr
      ⟨hc.1,G.adj_symm ha,List.isChain_cons_cons.mpr ⟨hb,hc.2.2⟩⟩
  have hlen := hp.2 (l ++ a::u::b::r) ⟨by simp,hnd,hc'⟩
  simp at hlen <;> omega

theorem omitted_neighbor_in_path {u : V} {p : List V}
    (hp : Longest G p) (hu : u ∉ p) (hanti : CoSimplicial G u)
    (v : V) (hv : G.Adj u v) : v ∈ p := by
  classical
  by_contra hmiss
  have hlen := longest_two G hp hv
  cases p with
  | nil => simp at hlen <;> omega
  | cons a t =>
    cases t with
    | nil => simp at hlen <;> omega
    | cons b r =>
      have ha : ¬G.Adj u a := omit_head G hp hu
      have hab : G.Adj a b := (List.isChain_cons_cons.mp hp.1.2.2).1
      have hb : G.Adj u b := by
        by_contra h
        exact (hanti a b ha h) hab
      have htail : PathList G (b::r) :=
        ⟨by simp,(List.nodup_cons.mp hp.1.2.1).2,
          (List.isChain_cons_cons.mp hp.1.2.2).2⟩
      have hunot : u ∉ b::r := fun h => hu (by simp [h])
      have hvnot : v ∉ b::r := fun h => hmiss (by simp [h])
      have hvu : v ≠ u := (G.ne_of_adj hv).symm
      have hnew := prepend_path G htail hunot hb
      have hvnot' : v ∉ u::b::r := by simp [hvu,hvnot]
      have hnew' := prepend_path G hnew hvnot' (G.adj_symm hv)
      have hbad := hp.2 (v::u::b::r) hnew'
      simp at hbad <;> omega

end OPL179
