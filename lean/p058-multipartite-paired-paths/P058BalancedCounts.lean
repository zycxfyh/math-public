import P058Criterion
import P058CutoffArithmetic
import Mathlib.Data.Fintype.EquivFin

namespace P058

variable {V C I : Type*} [Fintype V] [Fintype I]
    [DecidableEq V] [DecidableEq C] [DecidableEq I]
variable (c : V → C) (e : I × Bool ↪ V)

/-- Exactly two designated vertices per pair, by the actual endpoint embedding. -/
theorem ends_card : (ends e).card = 2 * Fintype.card I := by
  unfold ends
  rw [Finset.card_image_of_injective _ e.injective]
  simp [Nat.mul_comm]

theorem unused_card : (unused e).card = Fintype.card V - 2 * Fintype.card I := by
  unfold unused
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, ends_card]

/-- Same-color demands inject into the endpoints of the color by their starts. -/
theorem demand_color_le_ends (k : C) :
    (Finset.univ.filter (fun i : Demand c e => demandColor c e i = k)).card ≤
      colorCard c k (ends e) := by
  let D := Finset.univ.filter (fun i : Demand c e => demandColor c e i = k)
  let f : Demand c e → V := fun i => start e i.1
  have hf : Function.Injective f := by
    intro i j h
    apply Subtype.ext
    exact congrArg Prod.fst (e.injective h)
  have hs : D.image f ⊆ (ends e).filter (fun v => c v = k) := by
    intro v hv
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
    exact Finset.mem_filter.mpr
      ⟨endpoint_mem e i.1 false, (Finset.mem_filter.mp hi).2⟩
  have h := Finset.card_le_card hs
  rw [Finset.card_image_of_injective _ hf] at h
  exact h

theorem color_partition (k : C) :
    colorCard c k (unused e) + colorCard c k (ends e) =
      colorCard c k (Finset.univ : Finset V) := by
  let U := (unused e).filter (fun v => c v = k)
  let E := (ends e).filter (fun v => c v = k)
  have hd : Disjoint U E := by
    apply Finset.disjoint_left.mpr
    intro v hu he
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hu).1).2
      (Finset.mem_filter.mp he).1
  have hu : U ∪ E = (Finset.univ : Finset V).filter (fun v => c v = k) := by
    ext v
    by_cases hv : v ∈ ends e <;> simp [U, E, unused, hv]
  have h := Finset.card_union_of_disjoint hd
  rw [hu] at h
  exact h.symm

theorem color_complement_card (S : Finset V) (k : C) :
    colorCard c k S + (S.filter (fun v => c v ≠ k)).card = S.card := by
  have hd : Disjoint (S.filter (fun v => c v = k)) (S.filter (fun v => c v ≠ k)) := by
    apply Finset.disjoint_left.mpr
    intro v hv hw
    exact (Finset.mem_filter.mp hw).2 (Finset.mem_filter.mp hv).2
  have hu : S.filter (fun v => c v = k) ∪ S.filter (fun v => c v ≠ k) = S := by
    ext v
    by_cases hv : c v = k <;> simp [hv]
  have h := Finset.card_union_of_disjoint hd
  rw [hu] at h
  exact h.symm

/-- Every color class in the actual equal-part model has m vertices. -/
theorem balanced_colorCard (t m : ℕ) (k : Fin t) :
    colorCard (Prod.fst : Fin t × Fin m → Fin t) k
      (Finset.univ : Finset (Fin t × Fin m)) = m := by
  let f : Fin m → Fin t × Fin m := fun j => (k,j)
  have hf : Function.Injective f := fun i j h => congrArg Prod.snd h
  have he : (Finset.univ : Finset (Fin t × Fin m)).filter
      (fun v => v.1 = k) = Finset.univ.image f := by
    ext v
    rcases v with ⟨a,b⟩
    constructor
    · intro hv
      have ha := (Finset.mem_filter.mp hv).2
      exact Finset.mem_image.mpr ⟨b, Finset.mem_univ _, Prod.ext ha.symm rfl⟩
    · intro hv
      obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hv
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (congrArg Prod.fst hj).symm⟩
  unfold colorCard
  rw [he, Finset.card_image_of_injective _ hf]
  simp

/-- Universal constructive half of the exact balanced cutoff. No extra endpoint restrictions. -/
theorem balanced_sufficient (t m p : ℕ) (ht : 3 ≤ t) (hpos : 0 < p)
    (hcut : 3*p ≤ t*m)
    (e : Fin p × Bool ↪ Fin t × Fin m) : Cover Prod.fst e := by
  classical
  letI : Nonempty (Fin p) := ⟨⟨0,hpos⟩⟩
  let c : Fin t × Fin m → Fin t := Prod.fst
  have hd : Fintype.card (Demand c e) ≤ p := by
    have h := Fintype.card_le_of_injective
      (fun i : Demand c e => i.1) Subtype.val_injective
    simpa using h
  have hu : (unused e).card = t*m - 2*p := by
    simpa using unused_card e
  have h3m : 3*m ≤ t*m := Nat.mul_le_mul_right m ht
  apply sufficient c e
  refine ⟨?_, ?_, ?_⟩
  · omega
  · intro k
    have hd := demand_color_le_ends c e k
    have hpart := color_partition c e k
    have hclass := balanced_colorCard t m k
    change colorCard c k Finset.univ = m at hclass
    rw [hclass] at hpart
    have hcomp := color_complement_card c (unused e) k
    omega
  · intro k
    have hclass := balanced_colorCard t m k
    change colorCard c k Finset.univ = m at hclass
    rw [hclass]
    have hN : Fintype.card (Fin t × Fin m) = t*m := by simp
    have hpN : Fintype.card (Fin p) = p := by simp
    rw [hN,hpN]
    omega

end P058
