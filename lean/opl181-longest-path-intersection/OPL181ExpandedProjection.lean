import OPL181WeightedCore

namespace OPL181

variable {I : Type*}

def coreTag : Vertex ⊕ I → Option Vertex
  | .inl v => some v
  | .inr _ => none

def projectCore (p : List (Vertex ⊕ I)) : List Vertex :=
  p.filterMap coreTag

@[simp] theorem project_cons_core (v : Vertex) (p : List (Vertex ⊕ I)) :
    projectCore (Sum.inl v :: p) = v :: projectCore p := rfl

@[simp] theorem project_cons_interior (i : I) (p : List (Vertex ⊕ I)) :
    projectCore (Sum.inr i :: p) = projectCore p := rfl

theorem tag_some_iff (w : Vertex ⊕ I) (v : Vertex) :
    coreTag w = some v ↔ w = Sum.inl v := by
  cases w <;> simp [coreTag]

theorem core_mem_project (v : Vertex) (p : List (Vertex ⊕ I)) :
    v ∈ projectCore p ↔ Sum.inl v ∈ p := by
  unfold projectCore
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨w,hw,h⟩
    rw [(tag_some_iff w v).mp h] at hw
    exact hw
  · intro h
    exact ⟨Sum.inl v,h,rfl⟩

theorem project_nodup (p : List (Vertex ⊕ I)) (hn : p.Nodup) :
    (projectCore p).Nodup := by
  induction p with
  | nil => exact List.nodup_nil
  | cons w p ih =>
    have ht := (List.nodup_cons.mp hn).2
    cases w with
    | inl v =>
      rw [project_cons_core]
      exact List.nodup_cons.mpr
        ⟨fun h => (List.nodup_cons.mp hn).1 ((core_mem_project v p).mp h),ih ht⟩
    | inr i =>
      rw [project_cons_interior]
      exact ih ht

theorem project_reverse (p : List (Vertex ⊕ I)) :
    projectCore p.reverse = (projectCore p).reverse := by
  unfold projectCore
  exact List.filterMap_reverse

/-- An actual list gap between consecutive core vertices. Its middle consists
    only of interior vertices. To obtain this property for the subdivision,
    one must still show that every such gap traverses one entire core chain. -/
def GapEdges (p : List (Vertex ⊕ I)) : Prop :=
  ∀ a b : Vertex, ∀ pre middle post : List (Vertex ⊕ I),
    p = pre ++ (Sum.inl a :: (middle ++ (Sum.inl b :: post))) →
    (∀ w ∈ middle, coreTag w = none) → b ∈ neighbors a

theorem gap_edges_tail (w : Vertex ⊕ I) (p : List (Vertex ⊕ I))
    (hg : GapEdges (w::p)) : GapEdges p := by
  intro a b pre middle post h hm
  apply hg a b (w::pre) middle post
  · rw [List.cons_append,← h]
  · exact hm

theorem project_chain (p : List (Vertex ⊕ I)) (hg : GapEdges p) :
    (projectCore p).IsChain (fun a b => b ∈ neighbors a) := by
  induction p with
  | nil => exact List.isChain_nil
  | cons w p ih =>
    have ht := ih (gap_edges_tail w p hg)
    cases w with
    | inr i =>
      rw [project_cons_interior]
      exact ht
    | inl a =>
      rw [project_cons_core]
      cases hp : projectCore p with
      | nil => exact List.isChain_singleton a
      | cons b bs =>
        have hf : p.filterMap coreTag = b::bs := hp
        obtain ⟨middle,w,post,he,hm,hw,_⟩ := List.filterMap_eq_cons_iff.mp hf
        have hw' : w=Sum.inl b := (tag_some_iff w b).mp hw
        subst w
        have hab : b ∈ neighbors a := hg a b [] middle post (by simp [he]) hm
        have ht' : (b::bs).IsChain (fun a b => b ∈ neighbors a) := by
          simpa only [hp] using ht
        exact List.isChain_cons_cons.mpr ⟨hab,ht'⟩

end OPL181
