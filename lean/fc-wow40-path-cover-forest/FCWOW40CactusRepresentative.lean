/- Rooted fundamental-cycle representative. Every object below is an
   actual graph walk; the sole tree path is supplied by the already
   accepted spanning-tree and nearest-anchor theorems. -/
import FCWOW40FiniteDepthOrder

namespace FCWOW40CactusRepresentative
open SimpleGraph FCWOW40BridgeFiber FCWOW40CactusFundamental FCWOW40RootAnchor
variable {V : Type*} [DecidableEq V] {G T : SimpleGraph V} {r : V}

/-- The chosen cycle has one specified edge outside T, and the chosen
    anchor has the root-path segment property on its actual support.
    There is deliberately no assumed enumeration of all graph cycles. -/
structure RootedCycle (P : ∀ z : V, T.Walk r z) (e : Sym2 V) where
  origin : V
  raw : G.Walk origin origin
  isCycle : raw.IsCycle
  outside_mem : e∈raw.edges
  outside_unique : ∀ f∈raw.edges, f∉T.edgeSet → f=e
  anchor : V
  anchor_mem : anchor∈raw.support
  segment : ∀ z∈raw.support, anchor∈(P z).support ∧
    ∀ b∈(P z).support, (P anchor).length≤(P b).length → b∈raw.support

variable (P : ∀ z : V, T.Walk r z)

theorem exists_rooted_cycle (hP : ∀ z, (P z).IsPath)
    (hle : T≤G) (hTC : T.Connected) (hTA : AcyclicLiteral T)
    (e : Sym2 V) (heG : e∈G.edgeSet) (heT : e∉T.edgeSet) :
    Nonempty (RootedCycle (G:=G) P e) := by
  obtain ⟨u,v,p,q,_,hp,hq,he,hu,hs⟩ :=
    nonTree_edge_cycle hle hTC e heG heT
  obtain ⟨a,ha,_,_,hseg⟩ := nearest_path_anchor P hP hTA p hp
  refine ⟨⟨u,q,hq,he,hu,a,(hs a).mpr ha,?_⟩⟩
  intro z hz
  have hh := hseg z ((hs z).mp hz)
  exact ⟨hh.1,fun b hb hd => (hs b).mpr (hh.2 b hb hd)⟩

namespace RootedCycle

variable {P} {e f : Sym2 V}

def rotated (C : RootedCycle (G:=G) P e) : G.Walk C.anchor C.anchor :=
  C.raw.rotate C.anchor C.anchor_mem

theorem rotated_cycle (C : RootedCycle (G:=G) P e) : C.rotated.IsCycle :=
  (Walk.isCycle_rotate C.anchor_mem).mpr C.isCycle

theorem rotated_mem_iff (C : RootedCycle (G:=G) P e) (z : V) :
    z∈C.rotated.support ↔ z∈C.raw.support :=
  Walk.mem_support_rotate_iff C.raw C.anchor C.anchor_mem

theorem rotated_length (C : RootedCycle (G:=G) P e) :
    C.rotated.length=C.raw.length :=
  Walk.length_rotate C.raw C.anchor C.anchor_mem

/-- In depth order, a common vertex can only be the later anchor:
    both anchors lie on its root path, so the later anchor also lies on
    the earlier cycle. Two distinct outside edges exclude a second
    common vertex by the conventional cactus assumption. -/
theorem ordered_overlap (hc : CactusLiteral G)
    (C : RootedCycle (G:=G) P e) (D : RootedCycle (G:=G) P f)
    (he : e≠f) (heT : e∉T.edgeSet)
    (hd : (P C.anchor).length≤(P D.anchor).length)
    {z : V} (hzC : z∈C.rotated.support) (hzD : z∈D.rotated.support) :
    z=D.anchor := by
  have hzC' := (C.rotated_mem_iff z).mp hzC
  have hzD' := (D.rotated_mem_iff z).mp hzD
  have haC := (C.segment z hzC').2 D.anchor (D.segment z hzD').1 hd
  by_contra hn
  have same := hc C.raw D.raw C.isCycle D.isCycle hn
    hzC' haC hzD' D.anchor_mem
  have hem : e∈D.raw.edges := by
    change e∈D.raw.edgeSet
    rw [← same]
    exact C.outside_mem
  exact he (D.outside_unique e hem heT)

/-- A cycle containing a representative's outside edge has the same
    edge set and hence the same length and anchor. -/
theorem covers_actual_cycle (hc : CactusLiteral G)
    (C : RootedCycle (G:=G) P e)
    {v : V} (p : G.Walk v v) (hp : p.IsCycle) (he : e∈p.edges) :
    p.length=C.rotated.length ∧ C.anchor∈p.support := by
  have same := cactus_cycles_shared_edge hc p C.raw hp C.isCycle he C.outside_mem
  have hs := same_cycle_edge_length_support p C.raw hp C.isCycle same
  exact ⟨hs.1.trans C.rotated_length.symm,(hs.2 C.anchor).mpr C.anchor_mem⟩

end RootedCycle
end FCWOW40CactusRepresentative
