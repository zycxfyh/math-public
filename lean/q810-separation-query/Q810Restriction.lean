import Q810Query

/-! Exact query transport through an induced vertex part; no new graph representation. -/
namespace Q810
open SimpleGraph
variable {V : Type*} [LinearOrder V]

abbrev Part (A : Finset V) := ↥(A : Set V)

def partEmb (A : Finset V) : Part A ↪ V := Function.Embedding.subtype _

namespace Query

theorem ext_data {p q : Query V} (hl : p.left = q.left) (hr : p.right = q.right)
    (ht : p.kept = q.kept) : p = q := by
  apply Subtype.ext
  exact Prod.ext hl (Prod.ext hr ht)

def raise (A : Finset V) (q : Query (Part A)) : Query V :=
  ⟨(q.left.val, q.right.val, q.kept.map (partEmb A)), q.ordered,
    Finset.mem_map_of_mem (partEmb A) q.left_mem,
    Finset.mem_map_of_mem (partEmb A) q.right_mem⟩

@[simp] theorem raise_left (A : Finset V) (q : Query (Part A)) :
    (raise A q).left = q.left.val := rfl
@[simp] theorem raise_right (A : Finset V) (q : Query (Part A)) :
    (raise A q).right = q.right.val := rfl
@[simp] theorem raise_kept (A : Finset V) (q : Query (Part A)) :
    (raise A q).kept = q.kept.map (partEmb A) := rfl

theorem raise_injective (A : Finset V) : Function.Injective (raise A) := by
  intro p q h
  apply ext_data
  · apply Subtype.ext
    exact congrArg Query.left h
  · apply Subtype.ext
    exact congrArg Query.right h
  · exact Finset.map_injective (partEmb A) (congrArg Query.kept h)

theorem raise_subset (A : Finset V) (q : Query (Part A)) :
    (raise A q).kept ⊆ A := by
  intro w hw
  obtain ⟨x, hx, he⟩ := Finset.mem_map.mp hw
  exact he ▸ x.property

theorem raise_exists (A : Finset V) (q : Query V) (h : q.kept ⊆ A) :
    ∃ p : Query (Part A), raise A p = q := by
  classical
  let T : Finset (Part A) := A.attach.filter (fun x => x.val ∈ q.kept)
  let u : Part A := ⟨q.left, h q.left_mem⟩
  let v : Part A := ⟨q.right, h q.right_mem⟩
  have hu : u ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, q.left_mem⟩
  have hv : v ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, q.right_mem⟩
  let p : Query (Part A) := ⟨(u,v,T), q.ordered, hu,hv⟩
  refine ⟨p, ext_data rfl rfl ?_⟩
  change T.map (partEmb A) = q.kept
  ext w
  constructor
  · intro hw
    obtain ⟨x, hx, he⟩ := Finset.mem_map.mp hw
    exact he ▸ (Finset.mem_filter.mp hx).2
  · intro hw
    let x : Part A := ⟨w, h hw⟩
    exact Finset.mem_map.mpr
      ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hw⟩, rfl⟩

end Query

/-- Restricting twice gives the same retained graph, via Mathlib's actual Finset.equivMap. -/
noncomputable def raiseIso (G : SimpleGraph V) (A : Finset V) (q : Query (Part A)) :
    ((G.induce (A : Set V)).induce (q.kept : Set (Part A))) ≃g
      G.induce ((Query.raise A q).kept : Set V) where
  toEquiv := Finset.equivMap (partEmb A) q.kept
  map_rel_iff' := by
    intro a b
    rfl

theorem connected_raise (G : SimpleGraph V) (A : Finset V) (q : Query (Part A)) :
    connected (G.induce (A : Set V)) q ↔ connected G (Query.raise A q) := by
  exact (SimpleGraph.Iso.reachable_iff (φ := raiseIso G A q)
    (u := ⟨q.left,q.left_mem⟩) (v := ⟨q.right,q.right_mem⟩)).symm

variable [Fintype V]

theorem mismatches_restrict (G H : SimpleGraph V) (A : Finset V) :
    (mismatches (G.induce (A : Set V)) (H.induce (A : Set V))).image (Query.raise A) =
      (mismatches G H).filter (fun q => q.kept ⊆ A) := by
  classical
  ext q
  constructor
  · intro hq
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hq
    refine Finset.mem_filter.mpr ⟨?_, Query.raise_subset A p⟩
    rw [mem_mismatches] at hp ⊢
    simpa only [connected_raise] using hp
  · intro hq
    obtain ⟨hm,hs⟩ := Finset.mem_filter.mp hq
    obtain ⟨p,rfl⟩ := Query.raise_exists A q hs
    refine Finset.mem_image.mpr ⟨p, ?_, rfl⟩
    rw [mem_mismatches] at hm ⊢
    simpa only [connected_raise] using hm

theorem distance_restrict_count (G H : SimpleGraph V) (A : Finset V) :
    distance (G.induce (A : Set V)) (H.induce (A : Set V)) =
      ((mismatches G H).filter (fun q => q.kept ⊆ A)).card := by
  classical
  unfold distance
  calc
    _ = ((mismatches (G.induce (A : Set V)) (H.induce (A : Set V))).image
          (Query.raise A)).card := (Finset.card_image_of_injective _ (Query.raise_injective A)).symm
    _ = _ := congrArg Finset.card (mismatches_restrict G H A)

theorem distance_restrict_le (G H : SimpleGraph V) (A : Finset V) :
    distance (G.induce (A : Set V)) (H.induce (A : Set V)) ≤ distance G H := by
  classical
  rw [distance_restrict_count]
  exact Finset.card_le_card (Finset.filter_subset _ _)

end Q810
