import OPL181AllRoots
import OPL181ExpandedProjection
import OPL181ExpandedEdgeTrace

namespace OPL181

/-- A numerical decomposition of an actual expanded path, once its
    subdivision geometry has supplied the indicated exact data.
    The long cases retain the original route-condition hypotheses. -/
inductive ProjectedLength : List Vertex → Nat → Prop
  | short (p : List Vertex) (n : Nat) (h : n ≤ 124) : ProjectedLength p n
  | one (x : Vertex) (r : List Vertex) (a n : Nat)
      (hx : x∈terminals) (hn : (x::r).Nodup)
      (hc : (x::r).IsChain (fun a b => b∈neighbors a))
      (ha : a ≤ arm x) (he : n = a+pathWeight (x::r)) :
      ProjectedLength (x::r) n
  | oneInterior (x : Vertex) (r : List Vertex) (a t n : Nat) (z : Vertex)
      (hx : x∈terminals) (hn : (x::r).Nodup)
      (hc : (x::r).IsChain (fun a b => b∈neighbors a))
      (ha : a ≤ arm x)
      (hz : z ∈ neighbors ((x::r).getLastD x))
      (hp : some z ≠ (x::r).reverse[1]?)
      (ht : t < edgeWeight ((x::r).getLastD x) z)
      (he : n = a+pathWeight (x::r)+t) :
      ProjectedLength (x::r) n
  | two (x : Vertex) (r : List Vertex) (a b n : Nat)
      (hx : x∈terminals) (hn : (x::r).Nodup)
      (hc : (x::r).IsChain (fun a b => b∈neighbors a))
      (hy : (x::r).getLastD x ∈ terminals)
      (hxy : (x::r).getLastD x ≠ x)
      (ha : a ≤ arm x) (hb : b ≤ arm ((x::r).getLastD x))
      (he : n = a+pathWeight (x::r)+b) :
      ProjectedLength (x::r) n

theorem projected_length_good {p : List Vertex} {n : Nat}
    (h : ProjectedLength p n) : goodLength p n := by
  cases h with
  | short p n h =>
    exact ⟨by omega,fun he => by omega⟩
  | one x r a n hx hn hc ha he =>
    have h := (all_weighted_prefix x r hx hn hc).2
    unfold oneArmCondition at h
    dsimp only at h
    exact goodLength_weaken _ h.1 (by omega)
  | oneInterior x r a t n z hx hn hc ha hz hp ht he =>
    have h := (all_weighted_prefix x r hx hn hc).2
    unfold oneArmCondition at h
    dsimp only at h
    exact goodLength_weaken _ (h.2 z hz hp) (by omega)
  | two x r a b n hx hn hc hy hxy ha hb he =>
    have h := (all_weighted_prefix x r hx hn hc).1
    unfold routeCondition at h
    dsimp only at h
    exact goodLength_weaken _ (h hy hxy) (by omega)

theorem no_arm_projected_short {I : Type*}
    (R : Vertex ⊕ I → Vertex ⊕ I → Prop)
    (id : Vertex ⊕ I → Vertex ⊕ I → Fin 124)
    (hcollision : ∀ a b c d, R a b → R c d →
      id a b = id c d → a=c ∨ a=d)
    (p : List (Vertex ⊕ I)) (hn : p.Nodup) (hc : p.IsChain R) :
    ProjectedLength (projectCore p) (p.length-1) :=
  ProjectedLength.short _ _ (edgeTrace_bound 124 id R hcollision p hn hc)

theorem missing_reverse (p : List Vertex) :
    missing p.reverse = missing p := by
  simp [missing]

theorem goodLength_of_reverse (p : List Vertex) (n : Nat)
    (h : goodLength p.reverse n) : goodLength p n := by
  refine ⟨h.1,?_⟩
  intro he
  have hi := h.2 he
  rw [missing_reverse] at hi
  exact hi

/-- The actual path may be reversed to put its arm endpoint first. -/
theorem oriented_projected_length_good {I : Type*} (p : List (Vertex ⊕ I))
    (h : ProjectedLength (projectCore p) (p.length-1) ∨
      ProjectedLength (projectCore p.reverse) (p.length-1)) :
    goodLength (projectCore p) (p.length-1) := by
  rcases h with h|h
  · exact projected_length_good h
  · rw [project_reverse] at h
    exact goodLength_of_reverse _ _ (projected_length_good h)

end OPL181
