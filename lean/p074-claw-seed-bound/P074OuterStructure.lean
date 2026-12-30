/- P074 outer graph geometry, UNCOMPILED. Consumes the actual qualified
   P074BoundaryCore/Terminal declarations. No assumed flow theorem:
   the cap of one core neighbor will be discharged by absorb_one. -/
import P074BoundaryTerminal
namespace P074
open Finset SimpleGraph
open scoped BigOperators Classical
variable {V : Type*} [Fintype V]

noncomputable def exterior (U : Finset V) : Finset V := Finset.univ\U

noncomputable def neighborsIn (G : SimpleGraph V) (S : Finset V) (v : V) : Finset V :=
  S.filter (G.Adj v)

/-- The six-clique and at most one core neighbor per outside vertex
exclude every actual triangle in the exterior. -/
theorem exterior_triangle_free (G : SimpleGraph V) (h2 : NoTwoTriangles G)
    (U Q : Finset V) (hQ : G.IsNClique 6 Q) (hQU : Q⊆U)
    (hcap : ∀ x∈exterior U,(neighborsIn G U x).card≤1) :
    TriangleFreeOn G (exterior U) := by
  intro a ha b hb c hc hab hac hbc
  let T : Finset V := {a,b,c}
  have hT : G.IsNClique 3 T := SimpleGraph.is3Clique_triple_iff.mpr ⟨hab,hac,hbc⟩
  have hTB : T⊆exterior U := by
    intro v hv
    simp only [T,Finset.mem_insert,Finset.mem_singleton] at hv
    rcases hv with rfl|rfl|rfl <;> assumption
  let D := T.biUnion (fun t=>neighborsIn G Q t)
  have hDQ : D⊆Q := by
    intro v hv
    obtain ⟨t,ht,hv'⟩ := Finset.mem_biUnion.mp hv
    exact (Finset.mem_filter.mp hv').1
  have hsmall : ∀ t∈T,(neighborsIn G Q t).card≤1 := by
    intro t ht
    have hsub : neighborsIn G Q t⊆neighborsIn G U t := by
      intro v hv
      have hh := Finset.mem_filter.mp hv
      exact Finset.mem_filter.mpr ⟨hQU hh.1,hh.2⟩
    exact (Finset.card_le_card hsub).trans (hcap t (hTB ht))
  have hDc : D.card≤3 := by
    calc
      D.card ≤ ∑ t∈T,(neighborsIn G Q t).card := Finset.card_biUnion_le
      _ ≤ ∑ _t∈T,1 := Finset.sum_le_sum hsmall
      _ = 3 := by simp [hT.card_eq]
  have hrem : 3≤(Q\D).card := by
    rw [Finset.card_sdiff_of_subset hDQ,hQ.card_eq]
    omega
  obtain ⟨W,hW,hWc⟩ := Finset.exists_subset_card_eq hrem
  have hWQ : W⊆Q := fun v hv=>(Finset.mem_sdiff.mp (hW hv)).1
  have hWcl : G.IsNClique 3 W := ⟨hQ.isClique.subset (fun _ h=>hWQ h),hWc⟩
  have hdis : Disjoint T W := by
    apply Finset.disjoint_left.mpr
    intro v hv hw
    exact (Finset.mem_sdiff.mp (hTB hv)).2 (hQU (hWQ hw))
  obtain ⟨t,ht,w,hw,he⟩ := h2 T W hT hWcl hdis
  exact (Finset.mem_sdiff.mp (hW hw)).2
    (Finset.mem_biUnion.mpr ⟨t,ht,Finset.mem_filter.mpr ⟨hWQ hw,he⟩⟩)

/-- Every exterior vertex has two exterior neighbors and precisely one
core neighbor, using actual native degree. -/
theorem exterior_exact_degrees (G : SimpleGraph V) (hc : NoClaw G)
    (hδ : ∀ v,3≤G.degree v) (U : Finset V)
    (htf : TriangleFreeOn G (exterior U))
    (hcap : ∀ x∈exterior U,(neighborsIn G U x).card≤1) :
    ∀ x∈exterior U,(neighborsIn G U x).card=1 ∧
      (neighborsIn G (exterior U) x).card=2 := by
  intro x hx
  have hBcap : (neighborsIn G (exterior U) x).card≤2 := by
    by_contra! hbig
    obtain ⟨a,ha,b,hb,c,hcc,hab,hac,hbc⟩ := Finset.two_lt_card.mp hbig
    have ha' := Finset.mem_filter.mp ha
    have hb' := Finset.mem_filter.mp hb
    have hc' := Finset.mem_filter.mp hcc
    rcases hc x a b c ha'.2 hb'.2 hc'.2 hab hac hbc with e|e|e
    · exact htf x hx a ha'.1 b hb'.1 ha'.2 hb'.2 e
    · exact htf x hx a ha'.1 c hc'.1 ha'.2 hc'.2 e
    · exact htf x hx b hb'.1 c hc'.1 hb'.2 hc'.2 e
  have hpart := Finset.card_filter_add_card_filter_not (s:=G.neighborFinset x)
    (fun v=>v∈U)
  have hUeq : (G.neighborFinset x).filter (fun v=>v∈U)=neighborsIn G U x := by
    ext v
    simp [neighborsIn] <;> tauto
  have hBeq : (G.neighborFinset x).filter (fun v=>v∉U)=
      neighborsIn G (exterior U) x := by
    ext v
    simp [neighborsIn,exterior] <;> tauto
  rw [hUeq,hBeq,SimpleGraph.card_neighborFinset_eq_degree] at hpart
  have hUcap := hcap x hx
  have hmin := hδ x
  omega

/-- Vertices attached to a fixed core vertex form a clique; a nonempty
fiber consists of exactly two adjacent exterior vertices. -/
theorem exterior_fiber (G : SimpleGraph V) (hc : NoClaw G) (U : Finset V)
    (htf : TriangleFreeOn G (exterior U))
    (hcore : ∀ u∈U,∃ v∈U,G.Adj u v)
    (hdeg : ∀ x∈exterior U,(neighborsIn G U x).card=1 ∧
      (neighborsIn G (exterior U) x).card=2) :
    ∀ u∈U,G.IsClique (neighborsIn G (exterior U) u : Set V) ∧
      ((neighborsIn G (exterior U) u).card=0 ∨
       (neighborsIn G (exterior U) u).card=2) := by
  intro u hu
  let F := neighborsIn G (exterior U) u
  obtain ⟨w,hw,huw⟩ := hcore u hu
  have hcl : G.IsClique (F : Set V) := by
    intro x hx y hy hxy
    have hx' := Finset.mem_filter.mp (show x∈F from hx)
    have hy' := Finset.mem_filter.mp (show y∈F from hy)
    have hxw : x≠w := fun e=>(Finset.mem_sdiff.mp hx'.1).2 (e.symm ▸ hw)
    have hyw : y≠w := fun e=>(Finset.mem_sdiff.mp hy'.1).2 (e.symm ▸ hw)
    have hxnot : ¬G.Adj x w := by
      intro he
      have hcard : (neighborsIn G U x).card≤1 := by rw [(hdeg x hx'.1).1]
      have heq := Finset.card_le_one.mp hcard u
        (Finset.mem_filter.mpr ⟨hu,hx'.2.symm⟩) w (Finset.mem_filter.mpr ⟨hw,he⟩)
      exact huw.ne heq
    have hynot : ¬G.Adj y w := by
      intro he
      have hcard : (neighborsIn G U y).card≤1 := by rw [(hdeg y hy'.1).1]
      have heq := Finset.card_le_one.mp hcard u
        (Finset.mem_filter.mpr ⟨hu,hy'.2.symm⟩) w (Finset.mem_filter.mpr ⟨hw,he⟩)
      exact huw.ne heq
    rcases hc u x y w hx'.2 hy'.2 huw hxy hxw hyw with e|e|e
    · exact e
    · exact (hxnot e).elim
    · exact (hynot e).elim
  refine ⟨hcl,?_⟩
  have hupper : F.card≤2 := by
    by_contra! hbig
    obtain ⟨a,ha,b,hb,c,hcc,hab,hac,hbc⟩ := Finset.two_lt_card.mp hbig
    exact htf a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1
      c (Finset.mem_filter.mp hcc).1 (hcl ha hb hab) (hcl ha hcc hac) (hcl hb hcc hbc)
  by_cases hzero : F.card=0
  · exact Or.inl hzero
  · right
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0<F.card by omega)
    have hx' := Finset.mem_filter.mp hx
    obtain ⟨a,ha,b,hb,hab⟩ := Finset.one_lt_card.mp
      (show 1<(neighborsIn G (exterior U) x).card by rw [(hdeg x hx'.1).2]; decide)
    have ha' := Finset.mem_filter.mp ha
    have hb' := Finset.mem_filter.mp hb
    have hau : a≠u := fun e=>(Finset.mem_sdiff.mp ha'.1).2 (e.symm ▸ hu)
    have hbu : b≠u := fun e=>(Finset.mem_sdiff.mp hb'.1).2 (e.symm ▸ hu)
    have hna : ¬G.Adj a b := htf x hx'.1 a ha'.1 b hb'.1 ha'.2 hb'.2
    have htwo : 1<F.card := by
      rcases hc x a b u ha'.2 hb'.2 hx'.2.symm hab hau hbu with e|e|e
      · exact (hna e).elim
      · exact Finset.one_lt_card.mpr
          ⟨x,hx,a,Finset.mem_filter.mpr ⟨ha'.1,e.symm⟩,ha'.2.ne⟩
      · exact Finset.one_lt_card.mpr
          ⟨x,hx,b,Finset.mem_filter.mpr ⟨hb'.1,e.symm⟩,hb'.2.ne⟩
    change F.card=2
    omega

/-- Any exterior vertex set closed under exterior adjacency is a disjoint
union of the complete two-element attachment fibers it meets. Its cardinality
is even, without constructing an artificial matching or cycle ordering. -/
theorem exterior_closed_even (G : SimpleGraph V) (U T : Finset V)
    (hTB : T⊆exterior U)
    (hclosed : ∀ x∈T,∀ y∈exterior U,G.Adj x y → y∈T)
    (hdeg : ∀ x∈exterior U,(neighborsIn G U x).card=1 ∧
      (neighborsIn G (exterior U) x).card=2)
    (hfiber : ∀ u∈U,G.IsClique (neighborsIn G (exterior U) u : Set V) ∧
      ((neighborsIn G (exterior U) u).card=0 ∨
       (neighborsIn G (exterior U) u).card=2)) :
    ∃ q : ℕ,T.card=2*q := by
  let C := U.filter (fun u=>∃ t∈T,G.Adj u t)
  let F : V → Finset V := fun u=>neighborsIn G (exterior U) u
  have hcover : C.biUnion F=T := by
    ext x
    constructor
    · intro hx
      obtain ⟨u,hu,hxF⟩ := Finset.mem_biUnion.mp hx
      have hu' := Finset.mem_filter.mp hu
      obtain ⟨t,ht,het⟩ := hu'.2
      have htF : t∈F u := Finset.mem_filter.mpr ⟨hTB ht,het⟩
      by_cases htx:t=x
      · exact htx ▸ ht
      · exact hclosed t ht x (Finset.mem_filter.mp hxF).1
          ((hfiber u hu'.1).1 htF hxF htx)
    · intro hx
      have hcard : 0<(neighborsIn G U x).card := by rw [(hdeg x (hTB hx)).1]; decide
      obtain ⟨u,hu⟩ := Finset.card_pos.mp hcard
      have hu' := Finset.mem_filter.mp hu
      exact Finset.mem_biUnion.mpr ⟨u,Finset.mem_filter.mpr ⟨hu'.1,⟨x,hx,hu'.2.symm⟩⟩,
        Finset.mem_filter.mpr ⟨hTB hx,hu'.2.symm⟩⟩
  have hdis : (C : Set V).PairwiseDisjoint F := by
    intro u hu v hv huv
    apply Finset.disjoint_left.mpr
    intro x hx hy
    have hx' := Finset.mem_filter.mp hx
    have hy' := Finset.mem_filter.mp hy
    have hc : (neighborsIn G U x).card≤1 := by rw [(hdeg x hx'.1).1]
    have hUu : u∈U := (Finset.mem_filter.mp (show u∈C from hu)).1
    have hUv : v∈U := (Finset.mem_filter.mp (show v∈C from hv)).1
    exact huv (Finset.card_le_one.mp hc u (Finset.mem_filter.mpr ⟨hUu,hx'.2.symm⟩)
      v (Finset.mem_filter.mpr ⟨hUv,hy'.2.symm⟩))
  have hfcard : ∀ u∈C,(F u).card=2 := by
    intro u hu
    have hu' := Finset.mem_filter.mp hu
    obtain ⟨t,ht,he⟩ := hu'.2
    have hnonempty : 0<(F u).card :=
      Finset.card_pos.mpr ⟨t,Finset.mem_filter.mpr ⟨hTB ht,he⟩⟩
    have hn : (neighborsIn G (exterior U) u).card≠0 := by
      change 0<(neighborsIn G (exterior U) u).card at hnonempty
      omega
    exact (hfiber u hu'.1).2.resolve_left hn
  refine ⟨C.card,?_⟩
  calc
    T.card = (C.biUnion F).card := by rw [hcover]
    _ = ∑ u∈C,(F u).card := Finset.card_biUnion hdis
    _ = ∑ _u∈C,2 := Finset.sum_congr rfl hfcard
    _ = 2*C.card := by simp [mul_comm]

#print axioms exterior_triangle_free
#print axioms exterior_exact_degrees
#print axioms exterior_fiber
#print axioms exterior_closed_even
end P074
