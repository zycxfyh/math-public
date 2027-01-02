import Q810CounterexampleCorePortAverage
import Q810CounterexampleRootMean
import Mathlib.Tactic.FieldSimp

namespace Q810.Counterexample
open SimpleGraph Finset
open scoped BigOperators

theorem rootPresent_absent_union {n : ℕ} (Y : CoverData n) (T : Finset (Fin 4)) :
    rootPresent Y T ∪ (core Y \ rootPresent Y T) = core Y := by
  classical
  ext x
  simp only [Finset.mem_union,Finset.mem_sdiff]
  have h : x∈rootPresent Y T → x∈core Y := fun hx=>rootPresent_subset Y T hx
  tauto

theorem rootPresent_absent_disjoint {n : ℕ} (Y : CoverData n) (T : Finset (Fin 4)) :
    Disjoint (rootPresent Y T) (core Y \ rootPresent Y T) := by
  classical
  rw [Finset.disjoint_left]
  intro x hx hy
  exact (Finset.mem_sdiff.mp hy).2 hx

theorem core_cond_paired_mean {n : ℕ} (Y : CoverData n) (T : Finset (Fin 4))
    {i j : Fin 4} (hi:i∈T) (hj:j∈T) (hne:i≠j) :
    condAvg (rootPresent Y T) (core Y \ rootPresent Y T)
      (fun S => ((portSet Y S i).card : ℚ) * (portSet Y S j).card) =
      coreWeight (rootMean Y) i * coreWeight (rootMean Y) j := by
  classical
  let P := rootPresent Y T
  let A := core Y \ P
  have hi' : rootLabel Y i∈P := (root_mem_present Y T i).mpr hi
  have hj' : rootLabel Y j∈P := (root_mem_present Y T j).mpr hj
  have hu : P∪A=core Y := rootPresent_absent_union Y T
  have hfree (k : Fin 4) : privateBlock Y k ⊆ Finset.univ \ (P∪A) := by
    rw [hu]
    intro x hx
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,privateBlock_not_core Y hx⟩
  change condAvg P A _ = _
  calc
    _ = condAvg P A
      (fun S=>portEval Y i (S∩privateBlock Y i) * portEval Y j (S∩privateBlock Y j)) := by
      unfold condAvg
      apply avg_congr
      intro R hR
      have hi'' : rootLabel Y i∈P∪R := Finset.mem_union.mpr (Or.inl hi')
      have hj'' : rootLabel Y j∈P∪R := Finset.mem_union.mpr (Or.inl hj')
      change ((portSet Y (P∪R) i).card : ℚ) * (portSet Y (P∪R) j).card =
        portEval Y i ((P∪R)∩privateBlock Y i) * portEval Y j ((P∪R)∩privateBlock Y j)
      rw [portEval_eq_card Y (P∪R) i hi'',portEval_eq_card Y (P∪R) j hj'']
    _ = avg (privateBlock Y i) (portEval Y i) *
      avg (privateBlock Y j) (portEval Y j) :=
      condAvg_separate P A _ _ (hfree i) (hfree j) (privateBlock_disjoint Y hne) _ _
    _ = _ := by rw [avg_portEval,avg_portEval]

theorem avg_sum_fixed {V I : Type*} [DecidableEq V] (U : Finset V)
    (F : Finset I) (f : I → Finset V → ℚ) :
    avg U (fun S=>∑ i∈F, f i S) = ∑ i∈F, avg U (f i) := by
  classical
  unfold avg
  rw [Finset.sum_comm,Finset.sum_div]

theorem condAvg_sum_fixed {V I : Type*} [DecidableEq V] [Fintype V]
    (P A : Finset V) (F : Finset I) (f : I → Finset V → ℚ) :
    condAvg P A (fun S=>∑ i∈F, f i S) = ∑ i∈F, condAvg P A (f i) := by
  unfold condAvg
  exact avg_sum_fixed _ F _

noncomputable def pointCoreCount {n : ℕ} (Y : CoverData n)
    (Q L : SimpleGraph (Fin 4)) (S : Finset (Label n)) : ℚ :=
  ∑ p∈coreBadPairs Q L (coreKeep Y S), ((portSet Y S p.1).card : ℚ) * (portSet Y S p.2).card

theorem normDistance_eq_avg {n : ℕ} (Y : CoverData n) (Q L : SimpleGraph (Fin 4)) :
    normDistance (liftedCore Y Q) (liftedCore Y L) =
      4 * avg (Finset.univ : Finset (Label n)) (pointCoreCount Y Q L) := by
  classical
  unfold normDistance avg
  rw [distance_core_weighted]
  simp only [Nat.cast_sum,Nat.cast_mul,Finset.card_univ,pointCoreCount]
  have hn : 4≤Fintype.card (Label n) := by
    simpa [core_card_four Y] using Finset.card_le_univ (core Y)
  have he : (2:ℚ)^(Fintype.card (Label n)) =
      4 * (2:ℚ)^(Fintype.card (Label n)-2) := by
    have h : Fintype.card (Label n)=2+(Fintype.card (Label n)-2) := by omega
    conv_lhs => rw [h]
    rw [pow_add]
    norm_num
  rw [he]
  field_simp
  rfl

theorem retention_partition {n : ℕ} (Y : CoverData n) (Q L : SimpleGraph (Fin 4))
    (S : Finset (Label n)) :
    pointCoreCount Y Q L S =
      ∑ T∈(Finset.univ : Finset (Fin 4)).powerset,
        if coreKeep Y S=T then
          ∑ p∈coreBadPairs Q L T, ((portSet Y S p.1).card : ℚ) * (portSet Y S p.2).card
        else 0 := by
  classical
  symm
  rw [Finset.sum_eq_single (coreKeep Y S)]
  · simp [pointCoreCount]
  · intro T hT hne
    simp [Ne.symm hne]
  · intro h
    exact (h (Finset.mem_powerset.mpr (Finset.subset_univ _))).elim

theorem avg_fixed_core_part {n : ℕ} (Y : CoverData n) (Q L : SimpleGraph (Fin 4))
    (T : Finset (Fin 4)) :
    avg (Finset.univ : Finset (Label n)) (fun S =>
      if coreKeep Y S=T then
        ∑ p∈coreBadPairs Q L T, ((portSet Y S p.1).card : ℚ) * (portSet Y S p.2).card
      else 0) =
    (1/16:ℚ) * ∑ p∈coreBadPairs Q L T,
      coreWeight (rootMean Y) p.1 * coreWeight (rootMean Y) p.2 := by
  classical
  let P := rootPresent Y T
  let A := core Y \ P
  let F := fun S : Finset (Label n) =>
    ∑ p∈coreBadPairs Q L T, ((portSet Y S p.1).card : ℚ) * (portSet Y S p.2).card
  have hP : P ⊆ Finset.univ \ (∅∪∅) := by simp
  have hA : A ⊆ Finset.univ \ (∅∪∅) := by simp
  have hd : Disjoint P A := rootPresent_absent_disjoint Y T
  have hu : P∪A=core Y := rootPresent_absent_union Y T
  have hc : P.card + A.card=4 := by
    rw [←Finset.card_union_of_disjoint hd,hu,core_card_four]
  have hp (S : Finset (Label n)) : coreKeep Y S=T ↔ P⊆S ∧ Disjoint S A :=
    coreKeep_eq_iff Y S T
  have hh := condAvg_refine (∅ : Finset (Label n)) ∅ P A hP hA hd F
  simp only [hc,Finset.empty_union] at hh
  have he : condAvg (∅ : Finset (Label n)) ∅
      (fun S=>if P⊆S ∧ Disjoint S A then F S else 0) =
      avg (Finset.univ : Finset (Label n))
        (fun S=>if coreKeep Y S=T then F S else 0) := by
    unfold condAvg
    simp only [Finset.empty_union,Finset.sdiff_empty,hp]
  rw [he] at hh
  change avg _ (fun S=>if coreKeep Y S=T then F S else 0)=_
  rw [hh,condAvg_sum_fixed]
  norm_num
  apply Finset.sum_congr rfl
  intro p hp'
  obtain ⟨hlt,hd'⟩:=(mem_coreBadPairs Q L T p).mp hp'
  obtain ⟨hi,hj⟩:=mismatch_retained Q L T p.1 p.2 hd'
  exact core_cond_paired_mean Y T hi hj hlt.ne

theorem avg_pointCoreCount {n : ℕ} (Y : CoverData n) (Q L : SimpleGraph (Fin 4)) :
    avg (Finset.univ : Finset (Label n)) (pointCoreCount Y Q L) =
      (1/16:ℚ)*weightedCore Q L (rootMean Y) := by
  classical
  calc
    _ = avg (Finset.univ : Finset (Label n)) (fun S=>
        ∑ T∈(Finset.univ : Finset (Fin 4)).powerset,
          if coreKeep Y S=T then
            ∑ p∈coreBadPairs Q L T, ((portSet Y S p.1).card : ℚ) * (portSet Y S p.2).card
          else 0) := by
        apply avg_congr
        exact fun S _=>retention_partition Y Q L S
    _ = _ := by
      rw [avg_sum_fixed]
      simp_rw [avg_fixed_core_part]
      rw [←Finset.mul_sum]
      rfl

theorem normDistance_weighted_core {n : ℕ} (Y : CoverData n) (Q L : SimpleGraph (Fin 4)) :
    normDistance (liftedCore Y Q) (liftedCore Y L) =
      weightedCore Q L (rootMean Y)/4 := by
  rw [normDistance_eq_avg,avg_pointCoreCount]
  ring

theorem core_distance : CoreDistanceGoal := by
  intro n Y
  refine ⟨graphG_ne_graphH Y,?_,?_⟩
  · rw [graphG_lifted,graphH_lifted,normDistance_weighted_core,weightedCore_H]
    ring
  · intro x y hx hy hne
    obtain ⟨i,rfl⟩:=(mem_core_iff Y x).mp hx
    obtain ⟨j,rfl⟩:=(mem_core_iff Y y).mp hy
    have hij : i≠j := fun he=>hne (congrArg (rootLabel Y) he)
    rw [graphG_lifted,liftedCore_edgeToggle Y pathCoreG hij,
        ←pathCoreToggle_eq,normDistance_weighted_core]
    have hm := (root_mean n Y).1
    have hl := weightedCore_toggle_lower (rootMean Y) (by linarith) hij
    have hp : 0 < rootMean Y * (rootMean Y-6) := mul_pos (by linarith) (by linarith)
    nlinarith

#print axioms core_cond_paired_mean
#print axioms normDistance_eq_avg
#print axioms avg_fixed_core_part
#print axioms normDistance_weighted_core
#print axioms core_distance
end Q810.Counterexample
