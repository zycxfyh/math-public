/- MIT. Copyright (c) 2026 Repository contributors. See LICENSE.
   Derived from threshold648-mod3/Conjectures/ConnectedEdgePartitions.lean by derive646.py. -/
import Conjectures.ConnectedEdgePartitions
import ZeroObstruction

namespace ConnectedEdgePartitions.ModZero
open Finset BEdge

def Enough (s : ℕ) : Prop :=
  s % 3 = 0 ∧ 648 ≤ s

theorem enough_of_ge {s : ℕ} (hs : 648 ≤ s) (hmod : s % 3 = 0) : Enough s := ⟨hmod,hs⟩

theorem enough_min {s : ℕ} (hs : Enough s) : 648 ≤ s := by
  unfold Enough at hs
  omega

/-- The common value of all deficits but one. -/
def dBase (s : ℕ) : ℕ := if s % 3 = 0 then 9 else if s % 3 = 1 then 8 else 7

/-- The deficits of Section 3. -/
def deficit (s : ℕ) (c : Fin 108) : ℕ :=
  if c = 0 then s + 324 - 107 * dBase s else dBase s

/-- The number of rungs of the two hubs of a block, minus one. -/
def rungs (s : ℕ) (c : Fin 108) (i : Fin 2) : ℕ :=
  if i = 0 then (2 * s - deficit s c - 6) / 3 / 2 - 1
  else (2 * s - deficit s c - 6) / 3 - (2 * s - deficit s c - 6) / 3 / 2 - 1

theorem deficit_spec {s : ℕ} (hs : Enough s) (c : Fin 108) :
    7 ≤ deficit s c ∧ deficit s c < s ∧ (2 * s - deficit s c - 6) % 3 = 0 := by
  unfold deficit dBase Enough at *
  split_ifs <;> omega

theorem deficit_sum {s : ℕ} (hs : Enough s) : ∑ c, deficit s c = s + 324 := by
  rw [Fin.sum_univ_succ]
  have h : ∀ c : Fin 107, deficit s c.succ = dBase s := fun c => by
    simp [deficit, Fin.succ_ne_zero]
  simp only [h, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  simp only [deficit, dBase, ite_true]
  unfold Enough at hs
  split_ifs <;> omega

theorem deficit_size {s : ℕ} (hs : Enough s) (c : Fin 108) :
    deficit s c + size (rungs s) c = 2 * s := by
  obtain ⟨h1, h2, h3⟩ := deficit_spec hs c
  have hsmin := enough_min hs
  simp only [size, rungs, ite_true, one_ne_zero, ite_false]
  omega

theorem deficit_ge_base {s : ℕ} (hs : Enough s) (c : Fin 108) : dBase s ≤ deficit s c := by
  unfold deficit dBase Enough at *
  split_ifs <;> omega

theorem rungs_small {s : ℕ} (hs : Enough s) (c : Fin 108) (i : Fin 2) :
    3 * (rungs s c i + 1) + 4 ≤ s := by
  obtain ⟨h1, h2, h3⟩ := deficit_spec hs c
  have hb := deficit_ge_base hs c
  unfold dBase at hb
  unfold Enough at hs
  unfold rungs
  split_ifs at hb ⊢ <;> omega

/-! ### The main theorem -/

/-- The graph `G` for the part size `s`. -/
def bigGraph (s : ℕ) : SimpleGraph (Vtx (Fin 108) (Fin 108) (rungs s)) :=
  edgeGraph (fstV nb) sndV

theorem bigGraph_card {s : ℕ} (hs : Enough s) : (bigGraph s).edgeSet.ncard = 215 * s := by
  rw [bigGraph, edgeGraph_edgeSet (fstV_ne_sndV nb), ← Set.image_univ,
    Set.ncard_image_of_injective _ (fun e e' h => ends_injective e e' h), Set.ncard_univ,
    Nat.card_eq_fintype_card, card_univ_eq, Fintype.card_fin]
  have h1 := sum_congr rfl fun c (_ : c ∈ (univ : Finset (Fin 108))) => deficit_size hs c
  rw [sum_add_distrib, deficit_sum hs, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h1
  omega

theorem skeleton_cubic (x : Fin 108) : #{q : Fin 108 × Fin 3 | nb q.1 q.2 = x} = 3 := by
  have : (univ.filter fun q : Fin 108 × Fin 3 => nb q.1 q.2 = x) = univ.image (incA x) := by
    ext ⟨c, k⟩
    simp only [mem_filter, mem_univ, true_and, mem_image, incA_spec]
  rw [this, card_image_of_injective _ (incA_injective x), card_univ, Fintype.card_fin]

theorem bigGraph_no_partition {s : ℕ} (hs : Enough s) : ¬ HasSPartition (bigGraph s) s := by
  classical
  have hmin := enough_min hs
  rintro ⟨k, P, hP⟩
  obtain ⟨rfl, hsize⟩ := hP.exact (by omega) (bigGraph_card hs)
  let ε : BEdge (Fin 108) (rungs s) → Sym2 (Vtx (Fin 108) (Fin 108) (rungs s)) :=
    fun e => s(fstV nb e, sndV e)
  have hrange : (bigGraph s).edgeSet = Set.range ε := edgeGraph_edgeSet (fstV_ne_sndV nb)
  -- the part that contains an edge
  have hex : ∀ e, ∃ i, ε e ∈ (P i).edgeSet := by
    intro e
    have : ε e ∈ ⋃ i, (P i).edgeSet := by rw [hP.cover, hrange]; exact ⟨e, rfl⟩
    exact Set.mem_iUnion.1 this
  choose own hown using hex
  have howner : ∀ e i, own e = i ↔ ε e ∈ (P i).edgeSet := by
    intro e i
    constructor
    · rintro rfl
      exact hown e
    · intro h
      by_contra hne
      exact Set.disjoint_left.1 (hP.disjoint hne) (hown e) h
  have H : Setup nb own s 108 (deficit s) :=
    { cardA := Fintype.card_fin _
      cardC := Fintype.card_fin _
      cardQ := by rw [Fintype.card_fin]
      two_le := by omega
      cubic := skeleton_cubic
      size_eq := deficit_size hs
      low := fun c => (deficit_spec hs c).1
      sum_eq := deficit_sum hs
      small := rungs_small hs
      large := by omega
      part := by
        intro i
        have : (P i).edgeSet = ε '' ↑(univ.filter fun e => own e = i) := by
          ext x
          simp only [coe_filter, mem_univ, true_and, Set.mem_image, Set.mem_ofPred_eq, howner]
          constructor
          · intro hx
            have : x ∈ Set.range ε := hrange ▸ (P i).edgeSet_subset hx
            obtain ⟨e, rfl⟩ := this
            exact ⟨e, hx, rfl⟩
          · rintro ⟨e, he, rfl⟩
            exact he
        have h := hsize i
        rwa [this, Set.ncard_image_of_injective _ fun e e' h => ends_injective e e' h,
          Set.ncard_coe_finset] at h
      tool := by
        intro Z e e' hee hz hz'
        obtain ⟨f, f', v, h1, h2, h3, h4, h5, h6⟩ := exists_meeting (fstV_ne_sndV nb)
          (hP.connected (own e)) Z (hown e) ((howner e' (own e)).1 hee.symm) hz hz'
        exact ⟨f, f', (howner f _).2 h1, (howner f' _).2 h2, h3, h4, meet_of_common_end h5 h6⟩ }
  obtain ⟨E,hE,hEL,hconn,hbad,hex⟩ := H.near_cycle_excluding nb_injective (by decide)
  exact four_obstruction (F := Link nb own) E hE hEL hconn hbad hex

/-- **The Jünger–Reinelt–Pulleyblank conjecture fails for large part sizes divisible by three.** For every
size satisfying `Enough s` there is a simple 3-connected cubic graph with exactly `215 * s` edges that has no
`s`-partition. The graph is also 3-edge-connected. -/
theorem exists_cubic_graph_without_partition (s : ℕ) (hs : Enough s) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (_ : DecidableRel G.Adj),
      G.IsRegularOfDegree 3 ∧ IsVertexConnected 3 G ∧ G.IsEdgeConnected 3 ∧
        G.edgeSet.ncard = 215 * s ∧ ¬ HasSPartition G s := by
  classical
  have hcut : CutThree (fstV nb : BEdge (Fin 108) (rungs s) → Vtx _ _ _) sndV :=
    cutThree fun XA XC h1 h2 => three_crossing XA XC h1 h2
  refine ⟨Vtx (Fin 108) (Fin 108) (rungs s), inferInstance, bigGraph s, inferInstance, ?_, ?_, ?_,
    bigGraph_card hs, bigGraph_no_partition hs⟩
  · exact edgeGraph_regular (fstV_ne_sndV nb) ends_injective (incV incA)
      (incV_injective incA_injective) (incV_spec incA_spec)
  · refine isVertexConnected_three (fstV_ne_sndV nb) (incV incA)
      (fun v e h => (incV_spec incA_spec v e).1 h) ?_ hcut
    have := Fintype.card_le_of_injective (Vtx.a : Fin 108 → Vtx (Fin 108) (Fin 108) (rungs s))
      fun x y h => Vtx.a.inj h
    rw [Fintype.card_fin] at this
    omega
  · exact isEdgeConnected_three (fstV_ne_sndV nb) ends_injective hcut

end ConnectedEdgePartitions.ModZero
