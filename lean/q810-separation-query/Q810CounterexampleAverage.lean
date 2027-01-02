import Q810FullCounterexampleStatement
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

namespace Q810.Counterexample
open Finset
open scoped BigOperators
variable {V : Type*} [DecidableEq V]

theorem avg_congr (U : Finset V) (f g : Finset V → ℚ)
    (h : ∀ S ⊆ U, f S = g S) : avg U f = avg U g := by
  unfold avg
  congr 1
  apply Finset.sum_congr rfl
  intro S hS
  exact h S (Finset.mem_powerset.mp hS)

theorem avg_one (U : Finset V) : avg U (fun _ => (1:ℚ)) = 1 := by
  unfold avg
  simp [Finset.card_powerset, Nat.cast_pow]

theorem powerset_sum_split (U W : Finset V) (h : Disjoint U W)
    (f : Finset V → Finset V → ℚ) :
    ((U ∪ W).powerset.sum (fun S => f (S ∩ U) (S ∩ W))) =
      (U.powerset ×ˢ W.powerset).sum (fun p => f p.1 p.2) := by
  classical
  have hd := Finset.disjoint_left.mp h
  refine Finset.sum_bij' (fun S _ => (S ∩ U, S ∩ W))
    (fun p _ => p.1 ∪ p.2) ?_ ?_ ?_ ?_ ?_
  · intro S hS
    exact Finset.mem_product.mpr
      ⟨Finset.mem_powerset.mpr (fun _ hx => (Finset.mem_inter.mp hx).2),
       Finset.mem_powerset.mpr (fun _ hx => (Finset.mem_inter.mp hx).2)⟩
  · intro p hp
    obtain ⟨hpU,hpW⟩ := Finset.mem_product.mp hp
    exact Finset.mem_powerset.mpr (fun x hx =>
      (Finset.mem_union.mp hx).elim
        (fun hx => Finset.mem_union.mpr (Or.inl (Finset.mem_powerset.mp hpU hx)))
        (fun hx => Finset.mem_union.mpr (Or.inr (Finset.mem_powerset.mp hpW hx))))
  · intro S hS
    have hs := Finset.mem_powerset.mp hS
    ext x
    constructor
    · intro hx
      exact (Finset.mem_union.mp hx).elim
        (fun hx => (Finset.mem_inter.mp hx).1) (fun hx => (Finset.mem_inter.mp hx).1)
    · intro hx
      rcases Finset.mem_union.mp (hs hx) with hu | hw
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_inter.mpr ⟨hx,hu⟩))
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_inter.mpr ⟨hx,hw⟩))
  · intro p hp
    obtain ⟨hpU,hpW⟩ := Finset.mem_product.mp hp
    have hu := Finset.mem_powerset.mp hpU
    have hw := Finset.mem_powerset.mp hpW
    apply Prod.ext
    · ext x
      constructor
      · intro hx
        obtain ⟨hm,hxU⟩ := Finset.mem_inter.mp hx
        exact (Finset.mem_union.mp hm).elim id (fun hxW => False.elim (hd hxU (hw hxW)))
      · intro hx
        exact Finset.mem_inter.mpr ⟨Finset.mem_union.mpr (Or.inl hx),hu hx⟩
    · ext x
      constructor
      · intro hx
        obtain ⟨hm,hxW⟩ := Finset.mem_inter.mp hx
        exact (Finset.mem_union.mp hm).elim (fun hxU => False.elim (hd (hu hxU) hxW)) id
      · intro hx
        exact Finset.mem_inter.mpr ⟨Finset.mem_union.mpr (Or.inr hx),hw hx⟩
  · intro S hS
    rfl

theorem avg_disjoint_prod (U W : Finset V) (h : Disjoint U W)
    (f g : Finset V → ℚ) :
    avg (U ∪ W) (fun S => f (S ∩ U) * g (S ∩ W)) =
      avg U f * avg W g := by
  classical
  unfold avg
  rw [powerset_sum_split U W h (fun a b => f a * g b), Finset.sum_product, ← Finset.sum_mul_sum,
    Finset.card_union_of_disjoint h, pow_add]
  exact (div_mul_div_comm _ _ _ _).symm

theorem avg_marginal (U W : Finset V) (h : U ⊆ W)
    (f : Finset V → ℚ) :
    avg W (fun S => f (S ∩ U)) = avg U f := by
  classical
  have he : U ∪ (W \ U) = W := by
    ext x
    simp only [Finset.mem_union,Finset.mem_sdiff]
    constructor
    · rintro (hx | ⟨hx,_⟩)
      · exact h hx
      · exact hx
    · intro hx
      by_cases hu : x ∈ U
      · exact Or.inl hu
      · exact Or.inr ⟨hx,hu⟩
  have hd : Disjoint U (W \ U) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    exact (Finset.mem_sdiff.mp hy).2 hx
  simpa only [he,mul_one,avg_one] using
    (avg_disjoint_prod U (W \ U) hd f (fun _ => (1:ℚ)))

theorem sum_powerset_condition (U P A : Finset V)
    (hP : P ⊆ U) (hA : A ⊆ U) (hPA : Disjoint P A)
    (f : Finset V → ℚ) :
    (U.powerset.sum (fun S => if P ⊆ S ∧ Disjoint S A then f S else 0)) =
      ((U \ (P ∪ A)).powerset.sum (fun T => f (P ∪ T))) := by
  classical
  rw [← Finset.sum_filter]
  have hd := Finset.disjoint_left.mp hPA
  symm
  refine Finset.sum_bij' (fun T _ => P ∪ T) (fun S _ => S \ P)
    ?_ ?_ ?_ ?_ ?_
  · intro T hT
    have ht := Finset.mem_powerset.mp hT
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_, ?_⟩
    · intro x hx
      exact (Finset.mem_union.mp hx).elim (fun hx => hP hx)
        (fun hx => (Finset.mem_sdiff.mp (ht hx)).1)
    · intro x hx
      exact Finset.mem_union.mpr (Or.inl hx)
    · rw [Finset.disjoint_left]
      intro x hx ha
      rcases Finset.mem_union.mp hx with hp | ht'
      · exact hd hp ha
      · exact (Finset.mem_sdiff.mp (ht ht')).2 (Finset.mem_union.mpr (Or.inr ha))
  · intro S hS
    obtain ⟨hm,hps,hsa⟩ := Finset.mem_filter.mp hS
    have hs := Finset.mem_powerset.mp hm
    have hsa' := Finset.disjoint_left.mp hsa
    apply Finset.mem_powerset.mpr
    intro x hx
    obtain ⟨hxS,hxP⟩ := Finset.mem_sdiff.mp hx
    refine Finset.mem_sdiff.mpr ⟨hs hxS,?_⟩
    intro hx
    exact (Finset.mem_union.mp hx).elim hxP (hsa' hxS)
  · intro T hT
    have ht := Finset.mem_powerset.mp hT
    ext x
    constructor
    · intro hx
      obtain ⟨hu,hp⟩ := Finset.mem_sdiff.mp hx
      exact (Finset.mem_union.mp hu).elim (fun h => False.elim (hp h)) id
    · intro hx
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_union.mpr (Or.inr hx),
        fun hp => (Finset.mem_sdiff.mp (ht hx)).2 (Finset.mem_union.mpr (Or.inl hp))⟩
  · intro S hS
    obtain ⟨_,hps,_⟩ := Finset.mem_filter.mp hS
    ext x
    constructor
    · intro hx
      exact (Finset.mem_union.mp hx).elim (fun hp => hps hp) (fun hx => (Finset.mem_sdiff.mp hx).1)
    · intro hx
      by_cases hp : x ∈ P
      · exact Finset.mem_union.mpr (Or.inl hp)
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_sdiff.mpr ⟨hx,hp⟩))
  · intro T hT
    rfl

variable [Fintype V]

theorem condAvg_refine (present absent P A : Finset V)
    (hP : P ⊆ Finset.univ \ (present ∪ absent))
    (hA : A ⊆ Finset.univ \ (present ∪ absent))
    (hPA : Disjoint P A) (f : Finset V → ℚ) :
    condAvg present absent (fun S => if P ⊆ S ∧ Disjoint S A then f S else 0) =
      (1 / (2:ℚ)^(P.card + A.card)) * condAvg (present ∪ P) (absent ∪ A) f := by
  classical
  let U := (Finset.univ : Finset V) \ (present ∪ absent)
  let B := P ∪ A
  let W := U \ B
  have hB : B ⊆ U := fun x hx => (Finset.mem_union.mp hx).elim (fun hp => hP hp) (fun ha => hA ha)
  have hP0 : ∀ x ∈ P, x ∉ present := fun x hx h =>
    (Finset.mem_sdiff.mp (hP hx)).2 (Finset.mem_union.mpr (Or.inl h))
  have hA0 : ∀ x ∈ A, x ∉ present := fun x hx h =>
    (Finset.mem_sdiff.mp (hA hx)).2 (Finset.mem_union.mpr (Or.inl h))
  have hind (S : Finset V) :
      (P ⊆ present ∪ S ∧ Disjoint (present ∪ S) A) ↔
        (P ⊆ S ∧ Disjoint S A) := by
    constructor
    · rintro ⟨hp,ha⟩
      refine ⟨?_,?_⟩
      · intro x hx
        exact (Finset.mem_union.mp (hp hx)).elim (fun hh => False.elim (hP0 x hx hh)) id
      · rw [Finset.disjoint_left]
        intro x hx hxa
        exact (Finset.disjoint_left.mp ha) (Finset.mem_union.mpr (Or.inr hx)) hxa
    · rintro ⟨hp,ha⟩
      refine ⟨fun x hx => Finset.mem_union.mpr (Or.inr (hp hx)),?_⟩
      rw [Finset.disjoint_left]
      intro x hx hxa
      exact (Finset.mem_union.mp hx).elim (hA0 x hxa) (fun hs => (Finset.disjoint_left.mp ha) hs hxa)
  have he : (Finset.univ : Finset V) \ ((present ∪ P) ∪ (absent ∪ A)) = W := by
    ext x
    simp only [W,U,B,Finset.mem_sdiff,Finset.mem_union,Finset.mem_univ,true_and]
    tauto
  have hcard : U.card = P.card + A.card + W.card := by
    have hb := Finset.card_union_of_disjoint hPA
    have hw := Finset.card_sdiff_of_subset hB
    have hle := Finset.card_le_card hB
    change W.card = U.card - B.card at hw
    change B.card = P.card + A.card at hb
    omega
  unfold condAvg
  change avg U (fun S => if P ⊆ present ∪ S ∧ Disjoint (present ∪ S) A then f (present ∪ S) else 0) = _
  rw [he]
  simp_rw [hind]
  unfold avg
  rw [sum_powerset_condition U P A hP hA hPA (fun S => f (present ∪ S))]
  change _ / (2:ℚ)^U.card = (1/(2:ℚ)^(P.card+A.card)) * _
  rw [hcard,pow_add]
  simp_rw [Finset.union_assoc]
  rw [div_mul_div_comm, one_mul]

theorem condAvg_separate (present absent U W : Finset V)
    (hU : U ⊆ Finset.univ \ (present ∪ absent))
    (hW : W ⊆ Finset.univ \ (present ∪ absent))
    (h : Disjoint U W) (f g : Finset V → ℚ) :
    condAvg present absent (fun S => f (S ∩ U) * g (S ∩ W)) =
      avg U f * avg W g := by
  classical
  let T := (Finset.univ : Finset V) \ (present ∪ absent)
  have hu (S : Finset V) : (present ∪ S) ∩ U = S ∩ U := by
    ext x
    constructor
    · intro hx
      obtain ⟨hs,hxU⟩ := Finset.mem_inter.mp hx
      exact Finset.mem_inter.mpr ⟨(Finset.mem_union.mp hs).elim
         (fun hp => False.elim ((Finset.mem_sdiff.mp (hU hxU)).2 (Finset.mem_union.mpr (Or.inl hp)))) id,hxU⟩
    · intro hx
      obtain ⟨hs,hxU⟩ := Finset.mem_inter.mp hx
      exact Finset.mem_inter.mpr ⟨Finset.mem_union.mpr (Or.inr hs),hxU⟩
  have hw (S : Finset V) : (present ∪ S) ∩ W = S ∩ W := by
    ext x
    constructor
    · intro hx
      obtain ⟨hs,hxW⟩ := Finset.mem_inter.mp hx
      exact Finset.mem_inter.mpr ⟨(Finset.mem_union.mp hs).elim
         (fun hp => False.elim ((Finset.mem_sdiff.mp (hW hxW)).2 (Finset.mem_union.mpr (Or.inl hp)))) id,hxW⟩
    · intro hx
      obtain ⟨hs,hxW⟩ := Finset.mem_inter.mp hx
      exact Finset.mem_inter.mpr ⟨Finset.mem_union.mpr (Or.inr hs),hxW⟩
  have hsub : U ∪ W ⊆ T := fun x hx => (Finset.mem_union.mp hx).elim (fun hu => hU hu) (fun hw => hW hw)
  unfold condAvg
  change avg T (fun S => f ((present ∪ S) ∩ U) * g ((present ∪ S) ∩ W)) = _
  simp_rw [hu,hw]
  calc
    _ = avg T (fun S => f ((S ∩ (U ∪ W)) ∩ U) * g ((S ∩ (U ∪ W)) ∩ W)) := by
      apply avg_congr
      intro S hS
      have h1 : (S ∩ (U ∪ W)) ∩ U = S ∩ U := by ext x; simp
      have h2 : (S ∩ (U ∪ W)) ∩ W = S ∩ W := by ext x; simp
      rw [h1,h2]
    _ = avg (U ∪ W) (fun S => f (S ∩ U) * g (S ∩ W)) :=
      avg_marginal (U ∪ W) T hsub (fun S => f (S ∩ U) * g (S ∩ W))
    _ = _ := avg_disjoint_prod U W h f g

end Q810.Counterexample
