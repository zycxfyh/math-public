import ConnectedSixGrouping

namespace ConnectedSix
universe u
variable {A B E : Type u} (L : A × Fin 3 ≃ E) (R : B × Fin 3 ≃ E)

abbrev Vertex (A B E : Type u) := A ⊕ (B ⊕ (E × Fin 14))

/-- Actual skeleton vertices and each edge's own fourteen internal block vertices. -/
def vertex (e : E) (i : Fin 16) : Vertex A B E :=
  if hi : i.val < 14 then .inr (.inr (e,⟨i.val,hi⟩))
  else if i.val=14 then .inl (L.symm e).1 else .inr (.inl (R.symm e).1)

theorem vertex_inj (e : E) : Function.Injective (vertex L R e) := by
  intro i j h
  unfold vertex at h
  split_ifs at h <;> simp_all <;> apply Fin.ext <;> omega

theorem internal_edge_eq {e f : E} {i j : Fin 16} (hi : i.val < 14)
    (h : vertex L R e i = vertex L R f j) : e=f := by
  unfold vertex at h
  split_ifs at h <;> simp_all

def edge (x : E × Fin 22) : Sym2 (Vertex A B E) :=
  Sym2.mk (vertex L R x.1 (ends x.2).1) (vertex L R x.1 (ends x.2).2)

theorem second_internal : ∀ i : Fin 22, (ends i).2.val < 14 := by decide

theorem edge_no_diag (x : E × Fin 22) : ¬ (edge L R x).IsDiag := by
  rw [edge, Sym2.mk_isDiag_iff]
  exact fun h => local_noloop x.2 (vertex_inj L R x.1 h)

theorem edge_injective : Function.Injective (edge L R) := by
  rintro ⟨e,i⟩ ⟨f,j⟩ h
  rcases (Sym2.mk_eq_mk_iff (p := (vertex L R e (ends i).1, vertex L R e (ends i).2))
     (q := (vertex L R f (ends j).1, vertex L R f (ends j).2))).mp h with h | h
  · have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    have ef := internal_edge_eq L R (second_internal i) h2
    subst f
    have he : ends i = ends j := Prod.ext (vertex_inj L R e h1) (vertex_inj L R e h2)
    exact Prod.ext rfl (local_simple i j (.inl he))
  · have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    have ef := internal_edge_eq L R (second_internal i) h2
    subst f
    exact Prod.ext rfl (local_simple i j (.inr ⟨vertex_inj L R e h1,vertex_inj L R e h2⟩))

/-- The original paper's inflated graph G(S), built from actual native undirected edges. -/
def inflated : SimpleGraph (Vertex A B E) := SimpleGraph.fromEdgeSet (Set.range (edge L R))

theorem inflated_edges : (inflated L R).edgeSet = Set.range (edge L R) := by
  unfold inflated
  rw [SimpleGraph.edgeSet_fromEdgeSet]
  ext x
  simp only [Set.mem_sdiff, Set.mem_range, Sym2.mem_diagSet]
  constructor
  · exact And.left
  · rintro ⟨e,rfl⟩
    exact ⟨⟨e,rfl⟩,edge_no_diag L R e⟩

noncomputable def nativeEdgeEquiv : (E × Fin 22) ≃ (inflated L R).edgeSet :=
  Equiv.ofBijective
    (fun x => ⟨edge L R x, by rw [inflated_edges]; exact ⟨x,rfl⟩⟩)
    ⟨fun x y h => edge_injective L R (congrArg Subtype.val h),
     fun x => by
       have hx : x.val ∈ Set.range (edge L R) := (inflated_edges L R) ▸ x.property
       obtain ⟨e,he⟩ := hx
       exact ⟨e,Subtype.ext he⟩⟩

def Shares (x y : Sym2 (Vertex A B E)) : Prop := ∃ v, v ∈ x ∧ v ∈ y

theorem touch_shares (e : E) (i j : Fin 22) (h : Touch i j) :
    Shares (edge L R (e,i)) (edge L R (e,j)) := by
  simp only [Shares,edge,Sym2.mem_iff]
  unfold Touch at h
  rcases h with h|h|h|h
  · exact ⟨_,.inl rfl,.inl (congrArg (vertex L R e) h)⟩
  · exact ⟨_,.inl rfl,.inr (congrArg (vertex L R e) h)⟩
  · exact ⟨_,.inr rfl,.inl (congrArg (vertex L R e) h)⟩
  · exact ⟨_,.inr rfl,.inr (congrArg (vertex L R e) h)⟩

theorem left_attach_touch (a : A) (i j : Fin 3) :
    Shares (edge L R (L (a,i),20)) (edge L R (L (a,j),20)) := by
  refine ⟨Sum.inl a,?_,?_⟩ <;>
    simp [edge,ends,vertex,Sym2.mem_iff]

theorem right_attach_touch (b : B) (i j : Fin 3) :
    Shares (edge L R (R (b,i),21)) (edge L R (R (b,j),21)) := by
  refine ⟨Sum.inr (.inl b),?_,?_⟩ <;>
    simp [edge,ends,vertex,Sym2.mem_iff]

-- #print axioms edge_injective
-- #print axioms inflated_edges
-- #print axioms nativeEdgeEquiv
end ConnectedSix
