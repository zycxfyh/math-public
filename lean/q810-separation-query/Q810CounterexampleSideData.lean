import Q810CounterexampleAttachmentRestriction
import Q810CounterexamplePrivateAverage

namespace Q810.Counterexample
open Finset SimpleGraph

/-- Concrete copy interface; both instances below are proved using the
actual native left/right embedding and restriction lemmas. -/
structure SideData {n : ℕ} (Y : CoverData n) where
  label : Fin n→Label n
  inj : Function.Injective label
  block : Fin 4
  block_label : ∀ u, blockOf (label u)=block
  retain : Finset (Label n)→Finset (Fin n)
  mem_retain : ∀ S u, u∈retain S ↔ label u∈S
  comp_lower : ∀ S u, compSize Y.G (retain S) u≤compSize (graphG Y) S (label u)

noncomputable def leftSide {n : ℕ} (Y : CoverData n) : SideData Y :=
  ⟨leftLabel,leftLabel_inj n,0,block_left,leftRetained,mem_leftRetained,compSize_left_le Y⟩
noncomputable def rightSide {n : ℕ} (Y : CoverData n) : SideData Y :=
  ⟨rightLabel,rightLabel_inj n,3,block_right,rightRetained,mem_rightRetained,compSize_right_le Y⟩

theorem cover_has_neighbor {n : ℕ} (Y : CoverData n) (x : Fin n) :
    ∃ y, Y.G.Adj x y:=by
  have hb : ∀ a : BaseV, ∃ z : BaseV, base.Adj a z:=by decide
  obtain ⟨z,hz⟩:=hb (Y.typ x)
  obtain ⟨y,hy,_⟩:=Y.lift_neigh x z hz
  exact ⟨y,hy.1⟩

/-- A cavity can be chosen avoiding any specified different vertex: if
there is a short path, exclude its first edge; otherwise any direction. -/
theorem cavity_away_from_vertex {n : ℕ} (Y : CoverData n) {x r : Fin n} (hne:x≠r) :
    ∃ y : Fin n, ∃ hxy : Y.G.Adj x y, r∉wordImage Y hxy := by
  classical
  by_cases h : ∃ P : Y.G.Walk x r, P.length≤2*R+1
  · obtain ⟨P,hP⟩:=h
    let Q:=P.bypass
    have hQ:Q.IsPath:=P.bypass_isPath
    have hQlen:Q.length≤P.length:=P.length_bypass_le_length
    have hpos:0<Q.length:=by
      by_contra! hh
      exact hne (SimpleGraph.Walk.eq_of_length_eq_zero (p:=Q) (by omega))
    let y:=Q.getVert 1
    have hxy:Y.G.Adj x y:=by
      have hh:=Q.adj_getVert_succ (i:=0) hpos
      simpa [y,SimpleGraph.Walk.getVert_zero] using hh
    refine ⟨y,hxy,?_⟩
    intro hr
    obtain ⟨p,hp,he⟩:=Finset.mem_image.mp hr
    obtain ⟨hpne,hpm⟩:=Finset.mem_erase.mp hp
    obtain ⟨hpl,hpv⟩:=(nodes_valid_iff R (arcOf Y hxy) p).mp hpm
    have hm:liftEnd Y x p∈Q.support:=by rw [he];exact Q.end_mem_support
    exact hpne (liftEnd_on_short_path Y hxy Q hQ hpos (hQlen.trans hP) rfl hpv hpl hm)
  · obtain ⟨y,hxy⟩:=cover_has_neighbor Y x
    refine ⟨y,hxy,?_⟩
    intro hr
    obtain ⟨p,hp,he⟩:=Finset.mem_image.mp hr
    obtain ⟨_,hpm⟩:=Finset.mem_erase.mp hp
    obtain ⟨hpl,hpv⟩:=(nodes_valid_iff R (arcOf Y hxy) p).mp hpm
    let W:Y.G.Walk x r:=(liftWalk Y x p (validPath_adjWord hpv)).copy rfl he
    apply h
    refine ⟨W,?_⟩
    have hl : W.length=p.length:=by
      change ((liftWalk Y x p (validPath_adjWord hpv)).copy rfl he).length=p.length
      rw [SimpleGraph.Walk.length_copy]
      exact liftWalk_length Y x p (validPath_adjWord hpv)
    rw [hl]
    omega

noncomputable def sideWordMap {n : ℕ} (Y : CoverData n) (E : SideData Y) (x : Fin n) :
    List BaseV→Label n := fun p=>E.label (liftEnd Y x p)

theorem sideWord_injective {n : ℕ} (Y : CoverData n) (E : SideData Y) {x y : Fin n}
    (hxy : Y.G.Adj x y) :
    Set.InjOn (sideWordMap Y E x) (pathDomain (arcOf Y hxy):Set (List BaseV)):=by
  intro p hp q hq he
  apply wordDomain_inj Y hxy hp hq
  exact E.inj he

theorem sideWord_block {n : ℕ} (Y : CoverData n) (E : SideData Y) {x y : Fin n}
    (hxy : Y.G.Adj x y) {z : Label n}
    (hz:z∈(pathDomain (arcOf Y hxy)).image (sideWordMap Y E x)) :
    blockOf z=E.block:=by
  obtain ⟨p,_,rfl⟩:=Finset.mem_image.mp hz
  exact E.block_label _

theorem sideWord_not_label {n : ℕ} (Y : CoverData n) (E : SideData Y)
    {x y r : Fin n} (hxy : Y.G.Adj x y) (hr:r∉wordImage Y hxy) :
    E.label r∉(pathDomain (arcOf Y hxy)).image (sideWordMap Y E x):=by
  intro hz
  obtain ⟨p,hp,he⟩:=Finset.mem_image.mp hz
  exact hr (Finset.mem_image.mpr ⟨p,hp,E.inj he⟩)

theorem sideWord_not_center {n : ℕ} (Y : CoverData n) (E : SideData Y)
    {x y : Fin n} (hxy : Y.G.Adj x y) :
    E.label x∉(pathDomain (arcOf Y hxy)).image (sideWordMap Y E x):=
  sideWord_not_label Y E hxy (root_not_wordImage Y hxy)

theorem sideGoodVia_eq {n : ℕ} (Y : CoverData n) (E : SideData Y)
    {x y : Fin n} (hxy : Y.G.Adj x y) (S : Finset (Label n)) :
    goodVia (arcOf Y hxy) (sideWordMap Y E x) S =
      (wordGoodCount Y hxy (E.retain S):ℚ) := by
  classical
  have hh:(pathDomain (arcOf Y hxy)).filter
      (fun p=>sideWordMap Y E x p∈S)=wordRetained Y hxy (E.retain S):=by
    unfold wordRetained
    ext p
    constructor
    · intro hh
      obtain ⟨hdom,hS⟩:=Finset.mem_filter.mp hh
      exact Finset.mem_filter.mpr ⟨hdom,(E.mem_retain S (liftEnd Y x p)).mpr hS⟩
    · intro hh
      obtain ⟨hdom,hS⟩:=Finset.mem_filter.mp hh
      exact Finset.mem_filter.mpr ⟨hdom,(E.mem_retain S (liftEnd Y x p)).mp hS⟩
  unfold goodVia wordGoodCount
  rw [hh]
  split <;> simp_all

theorem sideGoodVia_nonneg {n : ℕ} (Y : CoverData n) (E : SideData Y)
    {x y : Fin n} (hxy : Y.G.Adj x y) (S : Finset (Label n)) :
    0≤goodVia (arcOf Y hxy) (sideWordMap Y E x) S:=by
  rw [sideGoodVia_eq Y E hxy]
  exact Nat.cast_nonneg _

theorem sideGoodVia_le_global {n : ℕ} (Y : CoverData n) (E : SideData Y)
    {x y : Fin n} (hxy : Y.G.Adj x y) (S : Finset (Label n)) (hx:E.label x∈S) :
    goodVia (arcOf Y hxy) (sideWordMap Y E x) S ≤
      (compSize (graphG Y) S (E.label x):ℚ):=by
  rw [sideGoodVia_eq Y E hxy]
  exact_mod_cast (wordGoodCount_le_compSize Y hxy Y.G (keepsAway_self Y y) (E.retain S)
    ((E.mem_retain S x).mpr hx)).trans (E.comp_lower S x)

theorem sideWord_disjoint {n : ℕ} (Y : CoverData n) (E D : SideData Y)
    (hne:E.block≠D.block) {x y u v : Fin n}
    (hxy:Y.G.Adj x y) (huv:Y.G.Adj u v) :
    Disjoint ((pathDomain (arcOf Y hxy)).image (sideWordMap Y E x))
      ((pathDomain (arcOf Y huv)).image (sideWordMap Y D u)):=by
  rw [Finset.disjoint_left]
  intro z hz hz'
  exact hne ((sideWord_block Y E hxy hz).symm.trans (sideWord_block Y D huv hz'))

#print axioms cover_has_neighbor
#print axioms cavity_away_from_vertex
#print axioms sideWord_injective
#print axioms sideWord_block
#print axioms sideGoodVia_eq
#print axioms sideGoodVia_le_global
#print axioms sideWord_disjoint
end Q810.Counterexample
