import P111BinaryFlipCore

namespace P111BinaryFlip
open Finset
variable {V E I G : Type*} [DecidableEq V] [DecidableEq E] [DecidableEq I]
  [AddCommGroup G] [DecidableEq G]

/-- Edge identities are retained, including parallel edges. -/
structure LooplessGraph (V E : Type*) where
  src : E → V
  tgt : E → V
  loopless : ∀ e, src e ≠ tgt e

variable (A : LooplessGraph V E)
def incident (v : V) (X : Finset E) : Finset E :=
  X.filter fun e => A.src e = v ∨ A.tgt e = v

def Perfect (X : Finset E) : Prop := ∀ v, (incident A v X).card = 1

variable (cell : V → I)
def closed (X : Finset E) : Prop := ∀ e ∈ X, cell (A.src e) = cell (A.tgt e)

def rollback (X M : Finset E) (T : Finset I) : Finset E :=
  (X.filter fun e => cell (A.src e) ∉ T) ∪
  (M.filter fun e => cell (A.src e) ∈ T)

theorem incident_rollback (X M : Finset E) (T : Finset I)
    (hx : closed A cell X) (hm : closed A cell M) (v : V) :
    incident A v (rollback A cell X M T) =
      if cell v ∈ T then incident A v M else incident A v X := by
  have aux (Y : Finset E) (hy : closed A cell Y) (e : E)
      (he : e ∈ Y) (hi : A.src e = v ∨ A.tgt e = v) :
      cell (A.src e) = cell v := by
    rcases hi with h | h
    · rw [h]
    · rw [hy e he, h]
  by_cases hv : cell v ∈ T
  · rw [if_pos hv]
    ext e
    simp only [incident, rollback, Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨⟨hX,hT⟩ | ⟨hM,hT⟩,hi⟩
      · exact False.elim (hT (by rwa [aux X hx e hX hi]))
      · exact ⟨hM,hi⟩
    · rintro ⟨hM,hi⟩
      have hT : cell (A.src e) ∈ T := by rw [aux M hm e hM hi]; exact hv
      exact ⟨Or.inr ⟨hM,hT⟩,hi⟩
  · rw [if_neg hv]
    ext e
    simp only [incident, rollback, Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨⟨hX,hT⟩ | ⟨hM,hT⟩,hi⟩
      · exact ⟨hX,hi⟩
      · exact False.elim (hv (by simpa only [aux M hm e hM hi] using hT))
    · rintro ⟨hX,hi⟩
      have hT : cell (A.src e) ∉ T := by rw [aux X hx e hX hi]; exact hv
      exact ⟨Or.inl ⟨hX,hT⟩,hi⟩

theorem rollback_perfect {X M : Finset E} (T : Finset I)
    (hx : Perfect A X) (hm : Perfect A M)
    (hxc : closed A cell X) (hmc : closed A cell M) :
    Perfect A (rollback A cell X M T) := by
  intro v
  rw [incident_rollback A cell X M T hxc hmc v]
  split
  · exact hm v
  · exact hx v

def gain {H : Type*} [AddCommGroup H] (f : E → H)
    (X M : Finset E) (j : I) : H :=
  (∑ e ∈ M.filter (fun e => cell (A.src e) = j), f e) -
  ∑ e ∈ X.filter (fun e => cell (A.src e) = j), f e

theorem rollback_sum {H : Type*} [AddCommGroup H] (f : E → H)
    (X M : Finset E) (T : Finset I) :
    (∑ e ∈ rollback A cell X M T, f e) =
      (∑ e ∈ X, f e) + ∑ j ∈ T, gain A cell f X M j := by
  have hd : Disjoint (X.filter fun e => cell (A.src e) ∉ T)
      (M.filter fun e => cell (A.src e) ∈ T) := by
    apply Finset.disjoint_left.mpr
    intro e hx hm
    exact (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hm).2
  have hX := Finset.sum_filter_add_sum_filter_not X (fun e => cell (A.src e) ∈ T) f
  unfold rollback gain
  rw [Finset.sum_union hd, Finset.sum_sub_distrib,
    Finset.sum_fiberwise_eq_sum_filter, Finset.sum_fiberwise_eq_sum_filter]
  rw [← hX]
  abel

/-- Original perfect-matching consumer, strict improvement version.
Cell map closure is explicit; no graph cycle decomposition is claimed. -/
theorem strict_cell_proximity (X M : Finset E) (S : Finset I)
    (lab : E → G) (cost : E → ℚ) (F : Finset G)
    (hx : Perfect A X) (hm : Perfect A M)
    (hxc : closed A cell X) (hmc : closed A cell M)
    (hz : (∑ e ∈ X, lab e) ∉ F)
    (hopt : ∀ Y : Finset E, Perfect A Y → (∑ e ∈ Y, lab e) ∉ F →
      (∑ e ∈ X, cost e) ≤ ∑ e ∈ Y, cost e)
    (hcost : ∀ j ∈ S, gain A cell cost X M j < 0)
    (htwo : ∀ j ∈ S, gain A cell lab X M j + gain A cell lab X M j = 0) :
    2 ^ S.card ≤ F.card + 1 := by
  apply binary_cube_bound S (gain A cell lab X M) (∑ e ∈ X, lab e) F hz htwo
  intro T hT hne
  by_contra ha
  have hf := rollback_perfect A cell T hx hm hxc hmc
  have hl := rollback_sum A cell lab X M T
  have hnc : (∑ e ∈ rollback A cell X M T, lab e) ∉ F := by rwa [hl]
  have hc := hopt (rollback A cell X M T) hf hnc
  rw [rollback_sum A cell cost X M T] at hc
  have hs' : (0:ℚ) < ∑ j ∈ T, - gain A cell cost X M j :=
    Finset.sum_pos (fun j hj => neg_pos.mpr (hcost j (hT hj))) hne
  rw [Finset.sum_neg_distrib] at hs'
  have hs : (∑ j ∈ T, gain A cell cost X M j) < 0 := neg_pos.mp hs'
  linarith


/-- The tie-aware consumer uses the additive disagreement count |Y \ M|.
On perfect matchings it is half the symmetric-difference cardinality. -/
theorem lex_cell_proximity (X M : Finset E) (S : Finset I)
    (lab : E → G) (cost : E → ℚ) (F : Finset G)
    (hx : Perfect A X) (hm : Perfect A M)
    (hxc : closed A cell X) (hmc : closed A cell M)
    (hz : (∑ e ∈ X, lab e) ∉ F)
    (hMopt : ∀ Y : Finset E, Perfect A Y →
      (∑ e ∈ M, cost e) ≤ ∑ e ∈ Y, cost e)
    (hXopt : ∀ Y : Finset E, Perfect A Y → (∑ e ∈ Y, lab e) ∉ F →
      (∑ e ∈ X, cost e) < ∑ e ∈ Y, cost e ∨
      ((∑ e ∈ X, cost e) = ∑ e ∈ Y, cost e ∧
       (∑ e ∈ X, if e ∈ M then (0:ℚ) else 1) ≤
        ∑ e ∈ Y, if e ∈ M then (0:ℚ) else 1))
    (hchanged : ∀ j ∈ S, ∃ e ∈ X, e ∉ M ∧ cell (A.src e) = j)
    (htwo : ∀ j ∈ S, gain A cell lab X M j + gain A cell lab X M j = 0) :
    2 ^ S.card ≤ F.card + 1 := by
  let dis : E → ℚ := fun e => if e ∈ M then 0 else 1
  have hcost : ∀ j ∈ S, gain A cell cost X M j ≤ 0 := by
    intro j hj
    have hh := hMopt (rollback A cell M X {j})
      (rollback_perfect A cell {j} hm hx hmc hxc)
    rw [rollback_sum A cell cost M X {j}, Finset.sum_singleton] at hh
    unfold gain at hh ⊢
    linarith
  have hdis : ∀ j ∈ S, gain A cell dis X M j < 0 := by
    intro j hj
    have hm0 : (∑ e ∈ M.filter (fun e => cell (A.src e) = j), dis e) = 0 := by
      apply Finset.sum_eq_zero
      intro e he
      simp [dis, (Finset.mem_filter.mp he).1]
    obtain ⟨e, heX, heM, hej⟩ := hchanged j hj
    have hpos : (0:ℚ) < ∑ e' ∈ X.filter (fun e => cell (A.src e) = j), dis e' := by
      apply Finset.sum_pos'
      · intro i hi
        by_cases hiM : i ∈ M <;> simp [dis, hiM]
      · exact ⟨e, Finset.mem_filter.mpr ⟨heX,hej⟩, by simp [dis,heM]⟩
    unfold gain
    rw [hm0]
    linarith
  apply binary_cube_bound S (gain A cell lab X M) (∑ e ∈ X, lab e) F hz htwo
  intro T hT hne
  by_contra ha
  have hn : (∑ e ∈ rollback A cell X M T, lab e) ∉ F := by
    rwa [rollback_sum A cell lab X M T]
  have h := hXopt (rollback A cell X M T)
      (rollback_perfect A cell T hx hm hxc hmc) hn
  have hc : (∑ j ∈ T, gain A cell cost X M j) ≤ 0 :=
    Finset.sum_nonpos fun j hj => hcost j (hT hj)
  have hd' : (0:ℚ) < ∑ j ∈ T, - gain A cell dis X M j :=
    Finset.sum_pos (fun j hj => neg_pos.mpr (hdis j (hT hj))) hne
  rw [Finset.sum_neg_distrib] at hd'
  have hd : (∑ j ∈ T, gain A cell dis X M j) < 0 := neg_pos.mp hd'
  have hcostR := rollback_sum A cell cost X M T
  have hdisR := rollback_sum A cell dis X M T
  change (∑ e ∈ X, cost e) < (∑ e ∈ rollback A cell X M T, cost e) ∨
    ((∑ e ∈ X, cost e) = (∑ e ∈ rollback A cell X M T, cost e) ∧
      (∑ e ∈ X, dis e) ≤ ∑ e ∈ rollback A cell X M T, dis e) at h
  rcases h with h | ⟨_,h⟩
  · linarith
  · linarith

end P111BinaryFlip

