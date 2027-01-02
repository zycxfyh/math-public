/-
  P070 Section 6 original-facing raw inflation, static UNCOMPILED.
  The graph makes sense without a coloring; orientations are independent
  choices of the two endpoints of each actual native skeleton edge.
-/
import ConnectedSixFinal
import Mathlib.Combinatorics.SimpleGraph.Maps

namespace ConnectedSix
universe u
noncomputable section
open Classical

variable {V : Type u} (S : SimpleGraph V)
local instance : DecidableEq V := Classical.decEq V

structure EdgeOrder where
  pair : S.edgeSet → V × V
  correct : ∀ e, Sym2.mk (pair e).1 (pair e).2=e.val

def someEdgeOrder : EdgeOrder S where
  pair e := Classical.choose (Sym2.mk_surjective e.val)
  correct e := Classical.choose_spec (Sym2.mk_surjective e.val)

theorem EdgeOrder.adj (O : EdgeOrder S) (e : S.edgeSet) :
    S.Adj (O.pair e).1 (O.pair e).2 := by
  change Sym2.mk (O.pair e).1 (O.pair e).2 ∈ S.edgeSet
  rw [O.correct]
  exact e.property

theorem EdgeOrder.ne (O : EdgeOrder S) (e : S.edgeSet) :
    (O.pair e).1 ≠ (O.pair e).2 := S.ne_of_adj (O.adj S e)

theorem orders_same_or_swap (O Q : EdgeOrder S) (e : S.edgeSet) :
    O.pair e=Q.pair e ∨ O.pair e=(Q.pair e).swap := by
  have h : Sym2.mk (O.pair e).1 (O.pair e).2 =
      Sym2.mk (Q.pair e).1 (Q.pair e).2 :=
    (O.correct e).trans (Q.correct e).symm
  exact Sym2.mk_eq_mk_iff.mp h

abbrev RawVertex := V ⊕ (S.edgeSet × Fin 14)

def rawVertex (O : EdgeOrder S) (e : S.edgeSet) (i : Fin 16) : RawVertex S :=
  if hi : i.val<14 then .inr (e,⟨i.val,hi⟩)
  else if i.val=14 then .inl (O.pair e).1 else .inl (O.pair e).2

def rawEdge (O : EdgeOrder S) (z : S.edgeSet × Fin 22) : Sym2 (RawVertex S) :=
  Sym2.mk (rawVertex S O z.1 (ends z.2).1) (rawVertex S O z.1 (ends z.2).2)

def rawInflation (O : EdgeOrder S) : SimpleGraph (RawVertex S) :=
  SimpleGraph.fromEdgeSet (Set.range (rawEdge S O))

theorem rawVertex_inj (O : EdgeOrder S) (e : S.edgeSet) :
    Function.Injective (rawVertex S O e) := by
  have hn := O.ne S e
  intro i j h
  unfold rawVertex at h
  split_ifs at h <;> simp_all <;> apply Fin.ext <;> omega

theorem raw_internal_eq (O : EdgeOrder S) {e f : S.edgeSet} {i j : Fin 16}
    (hi : i.val<14) (h : rawVertex S O e i=rawVertex S O f j) : e=f := by
  unfold rawVertex at h
  split_ifs at h <;> simp_all

theorem rawEdge_inj (O : EdgeOrder S) : Function.Injective (rawEdge S O) := by
  rintro ⟨e,i⟩ ⟨f,j⟩ h
  change Sym2.mk (rawVertex S O e (ends i).1) (rawVertex S O e (ends i).2) =
    Sym2.mk (rawVertex S O f (ends j).1) (rawVertex S O f (ends j).2) at h
  rcases Sym2.eq_iff.mp h with ⟨h1,h2⟩|⟨h1,h2⟩
  · have ef := raw_internal_eq S O (second_internal i) h2
    subst f
    exact Prod.ext rfl (local_simple i j (.inl
      (Prod.ext (rawVertex_inj S O e h1) (rawVertex_inj S O e h2))))
  · have ef := raw_internal_eq S O (second_internal i) h2
    subst f
    exact Prod.ext rfl (local_simple i j (.inr
      ⟨rawVertex_inj S O e h1,rawVertex_inj S O e h2⟩))

theorem rawEdge_no_diag (O : EdgeOrder S) (z : S.edgeSet × Fin 22) :
    ¬ (rawEdge S O z).IsDiag := by
  rw [rawEdge,Sym2.mk_isDiag_iff]
  exact fun h => local_noloop z.2 (rawVertex_inj S O z.1 h)

theorem rawInflation_edges (O : EdgeOrder S) :
    (rawInflation S O).edgeSet=Set.range (rawEdge S O) := by
  unfold rawInflation
  rw [SimpleGraph.edgeSet_fromEdgeSet]
  ext x
  simp only [Set.mem_sdiff,Set.mem_range,Sym2.mem_diagSet]
  constructor
  · exact And.left
  · rintro ⟨z,rfl⟩
    exact ⟨⟨z,rfl⟩,rawEdge_no_diag S O z⟩

def rawEdgeEquiv (O : EdgeOrder S) : S.edgeSet × Fin 22 ≃ (rawInflation S O).edgeSet :=
  Equiv.ofBijective
    (fun z => ⟨rawEdge S O z,by rw [rawInflation_edges]; exact ⟨z,rfl⟩⟩)
    ⟨fun x y h => rawEdge_inj S O (congrArg Subtype.val h),
      fun x => by
        have hx : x.val ∈ Set.range (rawEdge S O) :=
          (rawInflation_edges S O) ▸ x.property
        obtain ⟨z,hz⟩ := hx
        exact ⟨z,Subtype.ext hz⟩⟩

/-- Restriction of the actual accepted flipVertex involution to internal vertices. -/
def flipInternal (i : Fin 14) : Fin 14 :=
  ![1,0,5,6,7,2,3,4,11,12,13,8,9,10] i

theorem flipInternal_involutive : Function.Involutive flipInternal := by
  unfold Function.Involutive
  decide

def orientationMap (O Q : EdgeOrder S) : RawVertex S → RawVertex S
  | .inl v => .inl v
  | .inr (e,i) => .inr (e,if O.pair e=Q.pair e then i else flipInternal i)

theorem orientationMap_inverse (O Q : EdgeOrder S) (v : RawVertex S) :
    orientationMap S Q O (orientationMap S O Q v)=v := by
  rcases v with v|⟨e,i⟩
  · rfl
  · by_cases h : O.pair e=Q.pair e
    · simp only [orientationMap, if_pos h, if_pos h.symm]
    · have h' : Q.pair e≠O.pair e := Ne.symm h
      simp only [orientationMap, if_neg h, if_neg h']
      rw [flipInternal_involutive i]

def orientationEquiv (O Q : EdgeOrder S) : RawVertex S ≃ RawVertex S where
  toFun := orientationMap S O Q
  invFun := orientationMap S Q O
  left_inv := orientationMap_inverse S O Q
  right_inv := orientationMap_inverse S Q O

theorem orientationMap_same (O Q : EdgeOrder S) (e : S.edgeSet) (i : Fin 16)
    (h : O.pair e=Q.pair e) :
    orientationMap S O Q (rawVertex S O e i)=rawVertex S Q e i := by
  unfold rawVertex
  split_ifs <;> simp [orientationMap,h]

theorem orientationMap_flip (O Q : EdgeOrder S) (e : S.edgeSet) (i : Fin 16)
    (hn : O.pair e≠Q.pair e) (h : O.pair e=(Q.pair e).swap) :
    orientationMap S O Q (rawVertex S O e i)=rawVertex S Q e (flipVertex i) := by
  have h1 : (O.pair e).1=(Q.pair e).2 := congrArg Prod.fst h
  have h2 : (O.pair e).2=(Q.pair e).1 := congrArg Prod.snd h
  fin_cases i <;> simp [orientationMap,rawVertex,flipVertex,flipInternal,hn,h1,h2]

theorem orientation_edge_image (O Q : EdgeOrder S) (z : S.edgeSet × Fin 22) :
    ∃ j : Fin 22, (rawEdge S O z).map (orientationMap S O Q)=rawEdge S Q (z.1,j) := by
  rcases z with ⟨e,i⟩
  by_cases h : O.pair e=Q.pair e
  · exact ⟨i,by simp only [rawEdge,Sym2.map_mk,orientationMap_same S O Q e _ h]⟩
  · have hs := (orders_same_or_swap S O Q e).resolve_left h
    obtain ⟨j,hj|hj⟩ := flip_edge_cover i
    · refine ⟨j,?_⟩
      simp only [rawEdge,Sym2.map_mk,orientationMap_flip S O Q e _ h hs]
      rw [show flipVertex (ends i).1=(ends j).1 from congrArg Prod.fst hj,
          show flipVertex (ends i).2=(ends j).2 from congrArg Prod.snd hj]
    · refine ⟨j,?_⟩
      simp only [rawEdge,Sym2.map_mk,orientationMap_flip S O Q e _ h hs]
      rw [show flipVertex (ends i).1=(ends j).2 from congrArg Prod.fst hj,
          show flipVertex (ends i).2=(ends j).1 from congrArg Prod.snd hj]
      exact Sym2.eq_swap

theorem orientation_adj (O Q : EdgeOrder S) {a b : RawVertex S}
    (h : (rawInflation S O).Adj a b) :
    (rawInflation S Q).Adj (orientationMap S O Q a) (orientationMap S O Q b) := by
  change Sym2.mk a b ∈ (rawInflation S O).edgeSet at h
  rw [rawInflation_edges] at h
  obtain ⟨z,hz⟩ := h
  obtain ⟨j,hj⟩ := orientation_edge_image S O Q z
  change Sym2.mk (orientationMap S O Q a) (orientationMap S O Q b) ∈
    (rawInflation S Q).edgeSet
  rw [rawInflation_edges]
  exact ⟨(z.1,j),hj.symm.trans (congrArg (Sym2.map (orientationMap S O Q)) hz)⟩

/-- The raw G(S) is independent, up to native graph isomorphism, of all
    per-edge endpoint orders, even for nonbipartite skeletons. -/
def rawOrientationIso (O Q : EdgeOrder S) :
    rawInflation S O ≃g rawInflation S Q where
  __ := orientationEquiv S O Q
  map_rel_iff' := by
    intro a b
    constructor
    · intro h
      have h' := orientation_adj S Q O h
      simpa only [orientationEquiv,Equiv.coe_fn_mk,orientationMap_inverse] using h'
    · exact orientation_adj S O Q

/-- A coloring supplies one convenient order, but not the definition of G(S). -/
def colorOrder (c : V→Bool) (hc : ∀ a b, S.Adj a b → c a≠c b) : EdgeOrder S where
  pair e := let a := (orientedEdgeEquiv S c hc).symm e
            (a.val.1.val,a.val.2.val)
  correct e := congrArg Subtype.val ((orientedEdgeEquiv S c hc).apply_symm_apply e)

def colorVertexEquiv (c : V→Bool) (hc : ∀ a b, S.Adj a b → c a≠c b) :
    Vertex (LeftSide c) (RightSide c) (OrientedEdge S c) ≃ RawVertex S :=
  (Equiv.sumAssoc _ _ _).symm.trans
    ((splitVertex c).sumCongr ((orientedEdgeEquiv S c hc).prodCongr (Equiv.refl _)))

theorem colorVertex_at (c : V→Bool) (hc : ∀ a b, S.Adj a b → c a≠c b)
    (e : OrientedEdge S c) (i : Fin 16) :
    colorVertexEquiv S c hc (endpointVertex (leftEnd S c) (rightEnd S c) e i)=
      rawVertex S (colorOrder S c hc) (orientedEdgeEquiv S c hc e) i := by
  unfold endpointVertex rawVertex
  split_ifs <;> simp [colorVertexEquiv,Equiv.sumAssoc,splitVertex,colorOrder,leftEnd,rightEnd]

theorem colorEdge_image (c : V→Bool) (hc : ∀ a b, S.Adj a b → c a≠c b)
    (z : OrientedEdge S c × Fin 22) :
    (endpointEdge (leftEnd S c) (rightEnd S c) z).map (colorVertexEquiv S c hc)=
      rawEdge S (colorOrder S c hc) (orientedEdgeEquiv S c hc z.1,z.2) := by
  simp only [endpointEdge,Sym2.map_mk,colorVertex_at,rawEdge]

/-- Native graph isomorphism between the old colour-split construction and
    the actual colour-independent graph, under the supplied proper coloring. -/
def colorInflationIso (c : V→Bool) (hc : ∀ a b, S.Adj a b → c a≠c b) :
    inflateBipartite S c ≃g rawInflation S (colorOrder S c hc) where
  __ := colorVertexEquiv S c hc
  map_rel_iff' := by
    intro a b
    change (rawInflation S (colorOrder S c hc)).Adj
      (colorVertexEquiv S c hc a) (colorVertexEquiv S c hc b) ↔
      (inflateBipartite S c).Adj a b
    rw [show rawInflation S (colorOrder S c hc) =
      SimpleGraph.fromEdgeSet (Set.range (rawEdge S (colorOrder S c hc))) from rfl]
    change (_ ∈ Set.range (rawEdge S (colorOrder S c hc)) ∧
      colorVertexEquiv S c hc a≠colorVertexEquiv S c hc b) ↔
      (_ ∈ Set.range (endpointEdge (leftEnd S c) (rightEnd S c)) ∧ a≠b)
    constructor
    · rintro ⟨⟨⟨e,i⟩,he⟩,hn⟩
      refine ⟨⟨((orientedEdgeEquiv S c hc).symm e,i),?_⟩,
        fun h => hn (congrArg (colorVertexEquiv S c hc) h)⟩
      apply Sym2.map.injective (colorVertexEquiv S c hc).injective
      rw [colorEdge_image,(orientedEdgeEquiv S c hc).apply_symm_apply]
      exact he
    · rintro ⟨⟨⟨e,i⟩,he⟩,hn⟩
      refine ⟨⟨(orientedEdgeEquiv S c hc e,i),?_⟩,
        fun h => hn ((colorVertexEquiv S c hc).injective h)⟩
      exact (colorEdge_image S c hc (e,i)).symm.trans (congrArg (Sym2.map (colorVertexEquiv S c hc)) he)

/-- Connected six-edge partitions are transported along literal native graph
    isomorphisms, not along a change in the partition predicate. -/
theorem partition_iso {W : Type u} {G : SimpleGraph V} {H : SimpleGraph W}
    (g : G ≃g H) : HasConnectedSixPartition G → HasConnectedSixPartition H := by
  rintro ⟨P,f,hf⟩
  let L := g.lineGraph
  refine ⟨P,f.trans L.toEquiv,?_⟩
  intro p
  let A := Set.range (fun i : Fin 6 => f (p,i))
  let B := Set.range (fun i : Fin 6 => (f.trans L.toEquiv) (p,i))
  have hb : Set.BijOn L A B := by
    refine ⟨?_,L.injective.injOn,?_⟩
    · rintro _ ⟨i,rfl⟩; exact ⟨i,rfl⟩
    · rintro _ ⟨i,rfl⟩; exact ⟨f (p,i),⟨i,rfl⟩,rfl⟩
  exact (L.induce hb).connected_iff.mp (hf p)

/-- Sufficient half on the *same* color-independent graph for every
    arbitrary orientation choice. The accepted Hall proof is reused. -/
theorem raw_cubic_bipartite_sufficient [Fintype V] [DecidableRel S.Adj]
    (O : EdgeOrder S) (h : S.IsBipartite) (hd : ∀ v, S.degree v=3) :
    HasConnectedSixPartition (rawInflation S O) := by
  obtain ⟨c,hc,hp⟩ := bipartite_cubic_inflation S h hd
  exact partition_iso ((colorInflationIso S c hc).trans
    (rawOrientationIso S (colorOrder S c hc) O)) hp

-- #print axioms rawEdgeEquiv
-- #print axioms rawOrientationIso
-- #print axioms colorInflationIso
-- #print axioms partition_iso
-- #print axioms raw_cubic_bipartite_sufficient

end
end ConnectedSix
