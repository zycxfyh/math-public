/- P074 original finite maximal-core consequence, UNCOMPILED.
   Only the existing K6-seed and direct boundary absorption lemmas are used. -/
import P074K5Seed
import P074RimAbsorb
import Mathlib.Data.Finset.Max
namespace P074
open Finset SimpleGraph
open scoped BigOperators Classical
variable {V : Type*} [Fintype V]

/-- A core has the actual all-boundaries property and no isolated vertex.
   The latter invariant is explicitly preserved under each absorption. -/
def GoodCore (G : SimpleGraph V) (Q U : Finset V) : Prop :=
  Q⊆U ∧ ZThreeConnectedOn G U ∧ ∀ u∈U,∃ v∈U,G.Adj u v

/-- Original all-boundaries conclusion from a native six-clique seed. -/
theorem k6_seed_boundary_connected (G : SimpleGraph V) (hc : NoClaw G)
    (h2 : NoTwoTriangles G) (hδ : ∀ v,3≤G.degree v)
    (Q : Finset V) (hQ : G.IsNClique 6 Q) :
    ZThreeConnectedOn G Finset.univ := by
  classical
  have hQgood : GoodCore G Q Q := by
    refine ⟨Subset.rfl,clique6_connected G Q hQ,?_⟩
    intro u hu
    have h : 0<(Q.erase u).card := by
      rw [Finset.card_erase_of_mem hu,hQ.card_eq]; decide
    obtain ⟨v,hv⟩ := Finset.card_pos.mp h
    exact ⟨v,Finset.mem_of_mem_erase hv,
      hQ.isClique hu (Finset.mem_of_mem_erase hv) (Finset.ne_of_mem_erase hv).symm⟩
  let Fam : Finset (Finset V) := Finset.univ.filter (GoodCore G Q)
  have hfam : Fam.Nonempty := ⟨Q,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hQgood⟩⟩
  obtain ⟨U,hU,hmax⟩ := Finset.exists_max_image Fam Finset.card hfam
  obtain ⟨hQU,hconn,hcore⟩ := (Finset.mem_filter.mp hU).2
  have hcap : ∀ x∈exterior U,(neighborsIn G U x).card≤1 := by
    intro x hx
    by_contra! hb
    have hnx : x∉U := (Finset.mem_sdiff.mp hx).2
    have hnew := absorb_one G U x hnx hconn (show 2≤(neighborsIn G U x).card by omega)
    have hnewcore : GoodCore G Q (U∪{x}) := by
      refine ⟨fun v hv=>Finset.mem_union.mpr (Or.inl (hQU hv)),hnew,?_⟩
      intro u hu
      rcases Finset.mem_union.mp hu with hu|hu
      · obtain ⟨v,hv,he⟩ := hcore u hu
        exact ⟨v,Finset.mem_union.mpr (Or.inl hv),he⟩
      · have he:u=x := Finset.mem_singleton.mp hu
        subst u
        obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0<(neighborsIn G U x).card by omega)
        have hv' := Finset.mem_filter.mp hv
        exact ⟨v,Finset.mem_union.mpr (Or.inl hv'.1),hv'.2⟩
    have hin : U∪{x}∈Fam := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hnewcore⟩
    have h := hmax _ hin
    have hcard : (U∪{x}).card=U.card+1 := by
      rw [show U∪{x}=insert x U by ext v; simp [or_comm],
        Finset.card_insert_of_notMem hnx]
    rw [hcard] at h
    omega
  by_cases hwhole:U=Finset.univ
  · exact hwhole ▸ hconn
  have hex : ∃ x,x∈exterior U := by
    by_contra! h
    apply hwhole
    ext v
    have hv : v∈U := by
      by_contra hn
      exact h v (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hn⟩)
    simp [hv]
  obtain ⟨x,hx⟩ := hex
  have htf := exterior_triangle_free G h2 U Q hQ hQU hcap
  have hdeg := exterior_exact_degrees G hc hδ U htf hcap
  have hfib := exterior_fiber G hc U htf hcore hdeg
  obtain ⟨n,hn,e,T,h3,hev,hT,hxT,hTB,hAdj⟩ := exterior_even_rim G U x hx hdeg hfib
  have hnew := absorb_even_rim G U T n hn h3 hev e hT hTB hAdj
    (fun v hv=>(hdeg v (hTB hv)).1) hconn
  have hgood : GoodCore G Q (U∪T) := by
    refine ⟨fun v hv=>Finset.mem_union.mpr (Or.inl (hQU hv)),hnew,?_⟩
    intro u hu
    rcases Finset.mem_union.mp hu with hu|hu
    · obtain ⟨v,hv,he⟩ := hcore u hu
      exact ⟨v,Finset.mem_union.mpr (Or.inl hv),he⟩
    · have hnbr : 0<(neighborsIn G U u).card := by rw [(hdeg u (hTB hu)).1]; decide
      obtain ⟨v,hv⟩ := Finset.card_pos.mp hnbr
      have hv' := Finset.mem_filter.mp hv
      exact ⟨v,Finset.mem_union.mpr (Or.inl hv'.1),hv'.2⟩
  have hin : U∪T∈Fam := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hgood⟩
  have h := hmax _ hin
  have hd : Disjoint U T := Finset.disjoint_left.mpr
    (fun v hv ht=>(Finset.mem_sdiff.mp (hTB ht)).2 hv)
  rw [Finset.card_union_of_disjoint hd] at h
  have hpos := Finset.card_pos.mpr ⟨x,hxT⟩
  omega

/-- Sufficient order 55, in the original claw/induced-two-triangle
   forbidden class, stated on the full native vertex carrier. -/
theorem order_ge55_boundary_connected (G : SimpleGraph V) (hc : NoClaw G)
    (h2 : NoTwoTriangles G) (hδ : ∀ v,3≤G.degree v) (h55 : 55≤Fintype.card V) :
    ZThreeConnectedOn G Finset.univ := by
  obtain ⟨Q,hQ⟩ := order_ge55_has_k6 G hc h2 hδ h55
  exact k6_seed_boundary_connected G hc h2 hδ Q hQ

#print axioms k6_seed_boundary_connected
#print axioms order_ge55_boundary_connected
end P074
