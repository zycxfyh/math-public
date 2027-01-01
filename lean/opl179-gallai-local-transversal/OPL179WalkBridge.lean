import OPL179Triangle
import Mathlib.Combinatorics.SimpleGraph.Paths

namespace OPL179

variable {V : Type*} (G : SimpleGraph V)

def LongestWalk {a b : V} (p : G.Walk a b) : Prop :=
  p.IsPath ∧ ∀ (x y : V) (q : G.Walk x y), q.IsPath → q.length ≤ p.length

def WalkGallaiVertex (u : V) : Prop :=
  ∀ (a b : V) (p : G.Walk a b), LongestWalk G p → u ∈ p.support

theorem support_pathList {a b : V} (p : G.Walk a b) (hp : p.IsPath) :
    PathList G p.support :=
  ⟨p.support_ne_nil,hp.support_nodup,p.isChain_adj_support⟩

theorem ofSupport_isPath {l : List V} (hl : PathList G l) :
    (SimpleGraph.Walk.ofSupport (G := G) l hl.1 hl.2.2).IsPath := by
  apply SimpleGraph.Walk.IsPath.mk'
  rw [SimpleGraph.Walk.support_ofSupport]
  exact hl.2.1

theorem longestWalk_iff {a b : V} (p : G.Walk a b) :
    LongestWalk G p ↔ Longest G p.support := by
  constructor
  · intro hp
    refine ⟨support_pathList G p hp.1,?_⟩
    intro l hl
    let q := SimpleGraph.Walk.ofSupport (G := G) l hl.1 hl.2.2
    have hs : q.support = l := SimpleGraph.Walk.support_ofSupport _ _
    have hc : q.IsPath := ofSupport_isPath G hl
    have hm := hp.2 _ _ q hc
    have he := q.length_support
    rw [hs] at he
    rw [p.length_support]
    omega
  · intro hp
    refine ⟨p.isPath_def.mpr hp.1.2.1,?_⟩
    intro x y q hq
    have hm := hp.2 q.support (support_pathList G q hq)
    rw [p.length_support,q.length_support] at hm
    omega

theorem walkGallai_iff (u : V) : WalkGallaiVertex G u ↔ GallaiVertex G u := by
  constructor
  · intro hu l hl
    let q := SimpleGraph.Walk.ofSupport (G := G) l hl.1.1 hl.1.2.2
    have hs : q.support = l := SimpleGraph.Walk.support_ofSupport _ _
    have hq : LongestWalk G q := (longestWalk_iff G q).mpr (by rw [hs]; exact hl)
    have hm := hu _ _ q hq
    rw [hs] at hm
    exact hm
  · intro hu a b p hp
    exact hu p.support ((longestWalk_iff G p).mp hp)

theorem native_coSimplicial_dichotomy (u : V) (hne : ∃ v, G.Adj u v)
    (hanti : CoSimplicial G u) :
    WalkGallaiVertex G u ∨ ∀ v, G.Adj u v → WalkGallaiVertex G v := by
  rcases coSimplicial_dichotomy G u hne hanti with h|h
  · exact Or.inl ((walkGallai_iff G u).mpr h)
  · exact Or.inr (fun v hv => (walkGallai_iff G v).mpr (h v hv))

theorem native_triangle_gallai (a b c : V)
    (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c)
    (h4 : NoFourClique G) (ht : TwoAttachments G a b c) :
    ∃ v, WalkGallaiVertex G v := by
  obtain ⟨v,hv⟩ := triangle_two_attachment_gallai G a b c hab hac hbc h4 ht
  exact ⟨v,(walkGallai_iff G v).mpr hv⟩

end OPL179
