import LovaszBasisPath

namespace LovaszMin.BoundaryComponents
open Classical
open BasisCatalog
noncomputable section
variable {n : Nat} (p q : Fin n→Fin n)
    (hp : Function.Involutive p) (hq : Function.Involutive q)

/-- Discard fixed-point loops and join the two original involutions. No
arbitrary path decomposition or simultaneous realizability assumption. -/
def unionGraph : SimpleGraph (Fin n) where
  Adj x y := x≠y ∧ (p x=y ∨ q x=y)
  symm := by
    constructor
    rintro x y ⟨hne,h|h⟩
    · exact ⟨hne.symm,Or.inl ((congrArg p h).symm.trans (hp x))⟩
    · exact ⟨hne.symm,Or.inr ((congrArg q h).symm.trans (hq x))⟩
  loopless := ⟨fun _ h=>h.1 rfl⟩

local notation "H" => unionGraph p q hp hq
include hp hq

def Boundary (p q : Fin n→Fin n) (x : Fin n) : Prop := p x=x ∨ q x=x

theorem p_reachable (v : Fin n) : (H).Reachable v (p v) := by
  by_cases he:v=p v
  · rw [←he]
  · exact SimpleGraph.Adj.reachable ⟨he,Or.inl rfl⟩

theorem q_reachable (v : Fin n) : (H).Reachable v (q v) := by
  by_cases he:v=q v
  · rw [←he]
  · exact SimpleGraph.Adj.reachable ⟨he,Or.inr rfl⟩

theorem boundary_neighbor_unique (x y z : Fin n)
    (hx : Boundary p q x) (hy : (H).Adj x y) (hz : (H).Adj x z) : y=z := by
  rcases hx with hh|hh
  · rcases hy.2 with h|h
    · exact False.elim (hy.1 (hh.symm.trans h))
    · rcases hz.2 with h'|h'
      · exact False.elim (hz.1 (hh.symm.trans h'))
      · exact h.symm.trans h'
  · rcases hy.2 with h|h
    · rcases hz.2 with h'|h'
      · exact h.symm.trans h'
      · exact False.elim (hz.1 (hh.symm.trans h'))
    · exact False.elim (hy.1 (hh.symm.trans h))

/-- A vertex fixed by p but not q has a second boundary in its
component, otherwise the component and its one-point deletion would
both have even cardinality under the two involutions. -/
theorem second_boundary (x : Fin n) (hpx : p x=x) (hqx : q x≠x) :
    ∃ y, y≠x ∧ Boundary p q y ∧ (H).Reachable x y := by
  by_contra hn
  let S := Finset.univ.filter (fun v=>(H).Reachable x v)
  have memS (v) : v∈S ↔ (H).Reachable x v :=
    ⟨fun h=>(Finset.mem_filter.mp h).2,fun h=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩
  have hxS : x∈S := (memS _).mpr (SimpleGraph.Reachable.refl _)
  have hbc (v) (hv:v∈S) (hb:Boundary p q v) : v=x := by
    by_contra he
    exact hn ⟨v,he,hb,(memS _).mp hv⟩
  have hpS (v) (hv:v∈S) : p v∈S :=
    (memS _).mpr (((memS _).mp hv).trans (p_reachable p q hp hq v))
  have hqS (v) (hv:v∈S) : q v∈S :=
    (memS _).mpr (((memS _).mp hv).trans (q_reachable p q hp hq v))
  obtain ⟨a,ha⟩ := closed_involution_even S q hq hqS (by
    intro v hv hh
    have he := hbc v hv (Or.inr hh)
    exact hqx (he ▸ hh))
  obtain ⟨b,hb⟩ := closed_involution_even (S.erase x) p hp (by
    intro v hv
    obtain ⟨hne,hvS⟩ := Finset.mem_erase.mp hv
    refine Finset.mem_erase.mpr ⟨?_,hpS v hvS⟩
    intro he
    have hh := hp v
    rw [he,hpx] at hh
    exact hne hh.symm) (by
    intro v hv he
    exact (Finset.mem_erase.mp hv).1 (hbc v (Finset.mem_erase.mp hv).2 (Or.inl he)))
  rw [Finset.card_erase_of_mem hxS] at hb
  have hpos := Finset.card_pos.mpr ⟨x,hxS⟩
  omega

/-- A simple path connecting two distinct boundary vertices contains
the whole component: interior vertices have no third neighbor, while
both endpoints have at most one neighbor. -/
theorem boundary_path_support {x y : Fin n} (hx : Boundary p q x)
    (hy : Boundary p q y) (hne : x≠y) {w : (H).Walk x y} (hw:w.IsPath) :
    ∀ v, (H).Reachable x v ↔ ∃ k≤w.length,w.getVert k=v := by
  have hlen : 0<w.length := by
    by_contra h
    have he:=w.getVert_length
    rw [show w.length=0 by omega,w.getVert_zero] at he
    exact hne he
  let S := fun v=>∃ k≤w.length,w.getVert k=v
  have hstart : S x := ⟨0,by omega,w.getVert_zero⟩
  have hclosed (u v) (hu:S u) (huv:(H).Adj u v) : S v := by
    obtain ⟨k,hk,rfl⟩ := hu
    by_cases hzero:k=0
    · subst k
      rw [w.getVert_zero] at huv
      have hfirst:=w.adj_getVert_succ hlen
      rw [w.getVert_zero] at hfirst
      exact ⟨1,by omega,boundary_neighbor_unique p q hp hq x _ _ hx hfirst huv⟩
    by_cases hend:k=w.length
    · subst k
      rw [w.getVert_length] at huv
      have hlast:=w.adj_getVert_succ (i:=w.length-1) (by omega)
      rw [show w.length-1+1=w.length by omega,w.getVert_length] at hlast
      exact ⟨w.length-1,by omega,boundary_neighbor_unique p q hp hq y _ _ hy hlast.symm huv⟩
    have hpv:= (w.adj_getVert_succ (i:=k-1) (by omega)).symm
    rw [show k-1+1=k by omega] at hpv
    have hnx:= w.adj_getVert_succ (i:=k) (by omega)
    have hdistinct : w.getVert (k-1)≠w.getVert (k+1) := by
      intro he
      have h := hw.getVert_injOn (show k-1≤w.length by omega) (show k+1≤w.length by omega) he
      omega
    rcases hpv.2 with hpr|hpr <;> rcases hnx.2 with hnext|hnext
    · exact False.elim (hdistinct (hpr.symm.trans hnext))
    · rcases huv.2 with h|h
      · exact ⟨k-1,by omega,hpr.symm.trans h⟩
      · exact ⟨k+1,by omega,hnext.symm.trans h⟩
    · rcases huv.2 with h|h
      · exact ⟨k+1,by omega,hnext.symm.trans h⟩
      · exact ⟨k-1,by omega,hpr.symm.trans h⟩
    · exact False.elim (hdistinct (hpr.symm.trans hnext))
  intro v
  constructor
  · intro hr
    have hseq := (SimpleGraph.reachable_iff_reflTransGen (G:=H) _ _).mp hr
    change S v
    clear hr
    induction hseq with
    | refl => exact hstart
    | tail _ he ih=>exact hclosed _ _ ih he
  · rintro ⟨k,hk,rfl⟩
    exact (w.take k).reachable

/-- No internal vertex of that path can be a boundary. -/
theorem boundary_path_only_ends {x y : Fin n} (hx : Boundary p q x)
    (hy : Boundary p q y) (hne : x≠y) {w : (H).Walk x y} (hw:w.IsPath)
    (z : Fin n) (hz : Boundary p q z) (hr : (H).Reachable x z) : z=x ∨ z=y := by
  obtain ⟨k,hk,rfl⟩ := (boundary_path_support p q hp hq hx hy hne hw z).mp hr
  by_cases hzero:k=0
  · subst k; exact Or.inl w.getVert_zero
  by_cases hend:k=w.length
  · subst k; exact Or.inr w.getVert_length
  have hpv:= (w.adj_getVert_succ (i:=k-1) (by omega)).symm
  rw [show k-1+1=k by omega] at hpv
  have hnx:= w.adj_getVert_succ (i:=k) (by omega)
  have he := boundary_neighbor_unique p q hp hq _ _ _ hz hpv hnx
  have h := hw.getVert_injOn (show k-1≤w.length by omega) (show k+1≤w.length by omega) he
  omega

/-- Any component entered from a nonisolated boundary has precisely two
boundary vertices, regardless of the number of shared pairs elsewhere. -/
theorem exactly_two_boundaries (x : Fin n) (hpx:p x=x) (hqx:q x≠x) :
    ∃! y, y≠x ∧ Boundary p q y ∧ (H).Reachable x y := by
  obtain ⟨y,hne,hy,hr⟩ := second_boundary p q hp hq x hpx hqx
  obtain ⟨w,hw⟩ := hr.exists_isPath
  exact ⟨y,⟨hne,hy,hr⟩,fun z ⟨hzn,hzb,hzr⟩=>
    (boundary_path_only_ends p q hp hq (Or.inl hpx) hy hne.symm hw z hzb hzr).resolve_left hzn⟩

#print axioms second_boundary
#print axioms boundary_path_support
#print axioms boundary_path_only_ends
#print axioms exactly_two_boundaries
end
end LovaszMin.BoundaryComponents
