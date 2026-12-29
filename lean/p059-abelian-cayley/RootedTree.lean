import TwoBlockPaths
import Mathlib.Combinatorics.SimpleGraph.Acyclic
namespace AbelianCayleyBound
open SimpleGraph
variable {V:Type*} [Fintype V]

def TreeDown (T:SimpleGraph V) (o:V) (x y:V) : Prop := T.dist o y<T.dist o x
def TreeUp (T:SimpleGraph V) (o:V) (x y:V) : Prop := TreeDown T o y x

-- T may be a spanning tree of Y; orient the remaining edges by the same total depth/label order.
def RootArrow (Y T:SimpleGraph V) (o:V) (x y:V) : Prop :=
  Y.Adj x y ∧ (TreeDown T o x y ∨
    (T.dist o x=T.dist o y ∧ Fintype.equivFin V x<Fintype.equivFin V y))

theorem root_orientation (Y T:SimpleGraph V) (o:V) : IsOrientation Y (RootArrow Y T o) := by
  intro x y
  constructor
  · constructor
    · intro h
      rcases lt_trichotomy (T.dist o y) (T.dist o x) with hlt|heq|hgt
      · exact Or.inl ⟨h,Or.inl hlt⟩
      · have hn:Fintype.equivFin V x≠Fintype.equivFin V y:=fun e=>Y.ne_of_adj h ((Fintype.equivFin V).injective e)
        rcases lt_or_gt_of_ne hn with hlt|hgt
        · exact Or.inl ⟨h,Or.inr ⟨heq.symm,hlt⟩⟩
        · exact Or.inr ⟨h.symm,Or.inr ⟨heq,hgt⟩⟩
      · exact Or.inr ⟨h.symm,Or.inl hgt⟩
    · rintro (⟨h,_⟩|⟨h,_⟩)
      · exact h
      · exact h.symm
  · rintro ⟨⟨_,h|⟨h,h'⟩⟩,⟨_,hh|⟨hh,hh'⟩⟩⟩
    · exact (not_lt_of_ge h.le) hh
    · exact (ne_of_lt h) hh
    · exact (ne_of_lt hh) h
    · exact (not_lt_of_ge h'.le) hh'

theorem tree_unique_parent {T:SimpleGraph V} (hT:T.IsTree) (o x a b:V)
    (ha:T.Adj x a) (hb:T.Adj x b) (hda:TreeDown T o x a) (hdb:TreeDown T o x b) : a=b := by
  obtain ⟨p,hp⟩:=hT.connected.exists_walk_length_eq_dist a o
  obtain ⟨q,hq⟩:=hT.connected.exists_walk_length_eq_dist b o
  have HEa:=hT.dist_eq_dist_add_one_of_adj o ha
  have HEb:=hT.dist_eq_dist_add_one_of_adj o hb
  have hpa:(SimpleGraph.Walk.cons ha p).length=T.dist x o:=by
    rw [SimpleGraph.Walk.length_cons,hp,T.dist_comm (u:=a) (v:=o),T.dist_comm (u:=x) (v:=o)]
    unfold TreeDown at hda
    omega
  have hqb:(SimpleGraph.Walk.cons hb q).length=T.dist x o:=by
    rw [SimpleGraph.Walk.length_cons,hq,T.dist_comm (u:=b) (v:=o),T.dist_comm (u:=x) (v:=o)]
    unfold TreeDown at hdb
    omega
  have E:(SimpleGraph.Walk.cons ha p)=(SimpleGraph.Walk.cons hb q):=
    (hT.existsUnique_path x o).unique
      ((SimpleGraph.Walk.cons ha p).isPath_of_length_eq_dist hpa)
      ((SimpleGraph.Walk.cons hb q).isPath_of_length_eq_dist hqb)
  have H:=congrArg (fun p:T.Walk x o=>p.getVert 1) E
  simpa [SimpleGraph.Walk.getVert_cons_succ] using H

-- Having once moved away from the root, a simple path cannot turn back toward it.
theorem tree_up_tail {T:SimpleGraph V} (hT:T.IsTree) (o:V) {v w:V} (p:T.Walk v w)
    (hp:p.IsPath) : ∀ a:V,T.Adj a v→TreeUp T o a v→a∉p.support→MonoWalk (TreeUp T o) p := by
  induction p with
  | nil => intro a _ _ _;exact mono_nil _ _ _
  | @cons u v w h p ih =>
    intro a hav havup hnot
    have hp':= (SimpleGraph.Walk.cons_isPath_iff h p).mp hp
    have hvup:TreeUp T o u v:=by
      have H:=hT.dist_eq_dist_add_one_of_adj o h
      unfold TreeUp TreeDown at *
      by_contra hn
      have hd:TreeDown T o u v:=by unfold TreeDown;omega
      have E:=tree_unique_parent hT o u a v hav.symm h havup hd
      apply hnot
      rw [E,SimpleGraph.Walk.support_cons]
      exact List.mem_cons_of_mem _ p.start_mem_support
    exact (mono_cons _ h p).mpr ⟨hvup,ih hp'.1 u h hvup hp'.2⟩

theorem tree_path_two_blocks {T:SimpleGraph V} (hT:T.IsTree) (o:V) {u v:V}
    (p:T.Walk u v) (hp:p.IsPath) :
    ∃z:V,∃q:T.Walk u z,∃r:T.Walk z v,
      q.length+r.length=p.length ∧ MonoWalk (TreeDown T o) q ∧ MonoWalk (TreeUp T o) r := by
  induction p with
  | nil => exact ⟨_,.nil,.nil,by simp,mono_nil _ _ _,mono_nil _ _ _⟩
  | @cons u v w h p ih =>
    have hp':=(SimpleGraph.Walk.cons_isPath_iff h p).mp hp
    by_cases hd:TreeDown T o u v
    · obtain ⟨z,q,r,he,hq,hr⟩:=ih hp'.1
      exact ⟨z,.cons h q,r,by simp only [SimpleGraph.Walk.length_cons];omega,
        (mono_cons _ h q).mpr ⟨hd,hq⟩,hr⟩
    · have hu:TreeUp T o u v:=by
        have H:=hT.dist_eq_dist_add_one_of_adj o h
        unfold TreeUp TreeDown at *
        omega
      have hm:=tree_up_tail hT o p hp'.1 u h hu hp'.2
      exact ⟨u,.nil,.cons h p,by simp,mono_nil _ _ _,(mono_cons _ h p).mpr ⟨hu,hm⟩⟩

theorem rooted_tree_routes {Y T:SimpleGraph V} (hTY:T≤Y) (hT:T.IsTree) (o:V)
    (B:Nat) (hB:∀u v:V,T.dist u v≤B) :
    ∀v w:V,∃z:V,∃p:T.Walk v z,∃q:T.Walk z w,
       p.length+q.length≤B ∧ MonoWalk (VerticalArrow (RootArrow Y T o) false) p ∧
       MonoWalk (VerticalArrow (RootArrow Y T o) true) q := by
  intro v w
  obtain ⟨p,hp,hl⟩:=hT.connected.exists_path_of_dist v w
  obtain ⟨z,p',q',he,hm,hm'⟩:=tree_path_two_blocks hT o p hp
  refine ⟨z,p',q',by rw [he,hl];exact hB _ _,?_,?_⟩
  · intro d hd
    exact ⟨hTY d.adj,Or.inl (hm d hd)⟩
  · intro d hd
    exact ⟨(hTY d.adj).symm,Or.inl (hm' d hd)⟩

theorem tree_dist_card {T:SimpleGraph V} (hT:T.IsTree) (v w:V) :
    T.dist v w≤Fintype.card V-1 := by
  obtain ⟨p,hp,hl⟩:=hT.connected.exists_path_of_dist v w
  have H:=hp.length_lt
  omega

theorem tree_dist_root_bound {T:SimpleGraph V} (hT:T.IsTree) (o:V) (R:Nat)
    (hR:∀v:V,T.dist o v≤R) (v w:V) :
    T.dist v w≤min (Fintype.card V-1) (2*R) := by
  apply le_min (tree_dist_card hT v w)
  have H:=hT.connected.dist_triangle (u:=v) (v:=o) (w:=w)
  rw [T.dist_comm (u:=v) (v:=o)] at H
  have H1:=hR v
  have H2:=hR w
  omega

#print axioms root_orientation
#print axioms tree_unique_parent
#print axioms tree_path_two_blocks
#print axioms rooted_tree_routes
#print axioms tree_dist_root_bound
end AbelianCayleyBound