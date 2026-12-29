import TreeProductTerminal
import Mathlib.Combinatorics.SimpleGraph.Diam
namespace AbelianCayleyBound
open SimpleGraph
variable {V:Type*} [Fintype V]

-- Direct shortest routes toward a root work in every connected graph.
-- The depth ties are oriented arbitrarily, and never occur along shortest trails to the root.
theorem shortest_root_down {Y:SimpleGraph V} (hY:Y.Connected) {v o:V}
    (p:Y.Walk v o) (hp:p.length=Y.dist v o) :
    MonoWalk (TreeDown Y o) p := by
  induction p with
  | nil => exact mono_nil _ _ _
  | @cons u v o h p ih =>
    have H:=hY.dist_triangle (u:=u) (v:=v) (w:=o)
    have hd:Y.dist u v=1:=SimpleGraph.dist_eq_one_iff_adj.mpr h
    have hl:=Y.dist_le p
    rw [hd] at H
    rw [SimpleGraph.Walk.length_cons] at hp
    have he:p.length=Y.dist v o:=by omega
    have hdown:TreeDown Y o u v:=by
      unfold TreeDown
      rw [Y.dist_comm (u:=o) (v:=v),Y.dist_comm (u:=o) (v:=u)]
      omega
    exact (mono_cons _ h p).mpr ⟨hdown,ih he⟩

theorem radius_root_routes (Y:SimpleGraph V) (hY:Y.Connected) (o:V) (R:Nat)
    (hR:∀v:V,Y.dist o v≤R) :
    ∀v w:V,∃z:V,∃p:Y.Walk v z,∃q:Y.Walk z w,
       p.length+q.length≤2*R ∧ MonoWalk (VerticalArrow (RootArrow Y Y o) false) p ∧
        MonoWalk (VerticalArrow (RootArrow Y Y o) true) q := by
  intro v w
  obtain ⟨p,hp⟩:=hY.exists_walk_length_eq_dist v o
  obtain ⟨q,hq⟩:=hY.exists_walk_length_eq_dist w o
  have H:=shortest_root_down hY p hp
  have H':=shortest_root_down hY q hq
  refine ⟨o,p,q.reverse,?_,?_,?_⟩
  · rw [SimpleGraph.Walk.length_reverse,hp,hq,Y.dist_comm (u:=v) (v:=o),Y.dist_comm (u:=w) (v:=o)]
    have H1:=hR v
    have H2:=hR w
    omega
  · intro d hd
    exact ⟨d.adj,Or.inl (H d hd)⟩
  · intro d hd
    have hm:=H' d.symm (SimpleGraph.Walk.mem_darts_reverse.mp hd)
    exact ⟨d.adj.symm,Or.inl hm⟩

-- Actual native extended graph radius, finite because connected.
theorem native_radius_attained (Y:SimpleGraph V) (hY:Y.Connected) :
    ∃o:V,∀v:V,Y.dist o v≤Y.radius.toNat := by
  letI : Nonempty V:=hY.nonempty
  obtain ⟨o,ho⟩:=Y.exists_eccent_eq_radius
  have hn:Y.radius≠⊤:=Y.radius_ne_top_iff.mpr hY
  refine ⟨o,?_⟩
  intro v
  have H:Y.edist o v≤Y.radius:=by rw [←ho];exact Y.edist_le_eccent
  exact ENat.toNat_le_toNat H hn

#print axioms shortest_root_down
#print axioms radius_root_routes
#print axioms native_radius_attained
end AbelianCayleyBound