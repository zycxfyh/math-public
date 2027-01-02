import Q810Toggle

namespace Q810
open SimpleGraph
universe u
variable {V : Type u} [LinearOrder V] [Fintype V]

def D (G : SimpleGraph V) : Prop :=
  ∀ H : SimpleGraph V, H ≠ G → ∃ u v : V, u ≠ v ∧
    distance G (edgeToggle G u v) ≤ distance G H

def B (G : SimpleGraph V) : Prop :=
  ∃ u v : V, u ≠ v ∧ distance G (edgeToggle G u v) ≤ 2 ^ (Fintype.card V - 2)

def Good (G : SimpleGraph V) : Prop := D G ∧ (Subsingleton V ∨ B G)

theorem graph_eq_subsingleton (h : Subsingleton V) (G H : SimpleGraph V) : G = H := by
  ext x y
  have he := h.elim x y
  subst y
  simp

theorem good_subsingleton (G : SimpleGraph V) (h : Subsingleton V) : Good G := by
  refine ⟨?_,Or.inl h⟩
  intro H hH
  exact False.elim (hH (graph_eq_subsingleton h H G))

theorem child_ne_parent_ne (A : Finset V) {u v : Part A} (hne : u ≠ v) :
    u.val ≠ v.val := fun h => hne (Subtype.ext h)

theorem join_child_dominates (G H : SimpleGraph V) (A : Finset V)
    (hG : CrossComplete G A) (hD : D (G.induce (A : Set V)))
    (hH : H.induce (A : Set V) ≠ G.induce (A : Set V)) :
    ∃ u v : V, u ≠ v ∧ distance G (edgeToggle G u v) ≤ distance G H := by
  obtain ⟨u,v,huv,hle⟩ := hD _ hH
  refine ⟨u.val,v.val,child_ne_parent_ne A huv,?_⟩
  rw [toggle_join_distance G A hG u v]
  exact hle.trans (distance_restrict_le G H A)

theorem join_competitor_le (G H : SimpleGraph V) (A : Finset V)
    (hG : CrossComplete G A)
    (ha : H.induce (A : Set V) = G.induce (A : Set V))
    (hb : H.induce (opposite A : Set V) = G.induce (opposite A : Set V)) :
    H ≤ G := by
  intro x y hxy
  by_cases hx : x ∈ A <;> by_cases hy : y ∈ A
  · have h : (H.induce (A : Set V)).Adj ⟨x,hx⟩ ⟨y,hy⟩ := hxy
    rw [ha] at h
    exact h
  · exact hG x y hx hy
  · exact (hG y x hy hx).symm
  · have h : (H.induce (opposite A : Set V)).Adj
        ⟨x,(mem_opposite A x).mpr hx⟩ ⟨y,(mem_opposite A y).mpr hy⟩ := hxy
    rw [hb] at h
    exact h

theorem D_join (G : SimpleGraph V) (A : Finset V) (hG : CrossComplete G A)
    (hA : D (G.induce (A : Set V))) (hB : D (G.induce (opposite A : Set V))) :
    D G := by
  classical
  intro H hH
  by_cases ha : H.induce (A : Set V) = G.induce (A : Set V)
  · by_cases hb : H.induce (opposite A : Set V) = G.induce (opposite A : Set V)
    · obtain ⟨u,v,hadj,_,hle⟩ := deletion_lower (join_competitor_le G H A hG ha hb) hH
      refine ⟨u,v,hadj.ne,?_⟩
      simpa [edgeToggle,hadj] using hle
    · exact join_child_dominates G H (opposite A) (cross_opposite G A hG) hB hb
  · exact join_child_dominates G H A hG hA ha

theorem union_same_restrictions (G H : SimpleGraph V) (A : Finset V)
    (hG : NoCross G A) (hH : NoCross H A)
    (ha : H.induce (A : Set V) = G.induce (A : Set V))
    (hb : H.induce (opposite A : Set V) = G.induce (opposite A : Set V)) :
    H = G := by
  ext x y
  by_cases hx : x ∈ A <;> by_cases hy : y ∈ A
  · change (H.induce (A : Set V)).Adj ⟨x,hx⟩ ⟨y,hy⟩ ↔
      (G.induce (A : Set V)).Adj ⟨x,hx⟩ ⟨y,hy⟩
    rw [ha]
  · exact ⟨fun h => False.elim (hH x y hx hy h),fun h => False.elim (hG x y hx hy h)⟩
  · exact ⟨fun h => False.elim (hH y x hy hx h.symm),
      fun h => False.elim (hG y x hy hx h.symm)⟩
  · change (H.induce (opposite A : Set V)).Adj
      ⟨x,(mem_opposite A x).mpr hx⟩ ⟨y,(mem_opposite A y).mpr hy⟩ ↔
      (G.induce (opposite A : Set V)).Adj
      ⟨x,(mem_opposite A x).mpr hx⟩ ⟨y,(mem_opposite A y).mpr hy⟩
    rw [hb]

theorem union_child_dominates (G H : SimpleGraph V) (A : Finset V)
    (hG : NoCross G A) (hH : NoCross H A) (hD : D (G.induce (A : Set V)))
    (hne : H.induce (A : Set V) ≠ G.induce (A : Set V)) :
    ∃ u v : V, u ≠ v ∧ distance G (edgeToggle G u v) ≤ distance G H := by
  obtain ⟨u,v,huv,hle⟩ := hD _ hne
  refine ⟨u.val,v.val,child_ne_parent_ne A huv,?_⟩
  rw [toggle_union_distance G A hG u v,union_distance_exact G H A hG hH]
  have hm := Nat.mul_le_mul_right (2 ^ (opposite A).card) hle
  omega

theorem union_cross_competitor_lower (G H : SimpleGraph V) (A : Finset V)
    (hG : NoCross G A) (u v : V) (hu : u ∈ A) (hv : v ∉ A)
    (h : H.Adj u v) : 2 ^ (Fintype.card V - 2) ≤ distance G H := by
  have hne : u ≠ v := fun e => hv (e ▸ hu)
  have hn : ¬ G.Reachable u v := fun hr =>
    hv ((reachable_noCross_same G A hG hr).mp hu)
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact cross_add_lower hlt hn h
  · exact cross_add_lower hlt (fun hr => hn hr.symm) h.symm

theorem D_union_of_cap (G : SimpleGraph V) (A : Finset V) (hG : NoCross G A)
    (hA : D (G.induce (A : Set V))) (hB : D (G.induce (opposite A : Set V)))
    (hcap : B G) : D G := by
  classical
  intro H hne
  by_cases hH : NoCross H A
  · by_cases ha : H.induce (A : Set V) = G.induce (A : Set V)
    · by_cases hb : H.induce (opposite A : Set V) = G.induce (opposite A : Set V)
      · exact False.elim (hne (union_same_restrictions G H A hG hH ha hb))
      · exact union_child_dominates G H (opposite A)
          (noCross_opposite G A hG) (noCross_opposite H A hH) hB hb
    · exact union_child_dominates G H A hG hH hA ha
  · have hcross : ∃ u v : V, u ∈ A ∧ v ∉ A ∧ H.Adj u v := by
      by_contra hn
      apply hH
      intro x y hx hy ha
      exact hn ⟨x,y,hx,hy,ha⟩
    obtain ⟨x,y,hx,hy,ha⟩ := hcross
    obtain ⟨u,v,huv,hle⟩ := hcap
    exact ⟨u,v,huv,hle.trans (union_cross_competitor_lower G H A hG x y hx hy ha)⟩

end Q810
