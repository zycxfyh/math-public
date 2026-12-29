import P10SharpQuotientObserve
import P10NativeGuardOriginal
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! UNCOMPILED proposed eleven-dimensional rational example attaining
the same certified literal recurrence rank ten. No minimality claim. -/
noncomputable section
namespace P10SharpQuotient
open Q0Native
open scoped BigOperators

theorem dim11:Module.finrank ℚ V9=11:=by
  norm_num [V9,W9,Module.finrank_prod,Module.finrank_fin_fun]

theorem old_conditions:Conditions m12 weight12 E12 n12 S12:=
  P10SharpField.conditions (1:ℚ) (by norm_num) one_ne_zero

theorem conditions9:Conditions m9 weight9 E9 n9 S9:=
  conditions_map m12 m9 f f_mul f_surjective weight12 weight9 f_weight E12 n12 S12 old_conditions n9_not

theorem p9_idempotent:weight9 p9=1∧m9 p9 p9=p9:=by
  have hp:=P10SharpField.p_idempotent (1:ℚ)
  refine ⟨?_,?_⟩
  · change weight9 (f p12)=1
    rw [←f_weight]
    exact hp.1
  · change m9 (f p12) (f p12)=f p12
    rw [←f_mul,hp.2]

theorem pp_observe(i:ℕ):rankObs9 (pp m9 E9 i)=rankObs (pp m12 E12 i):=by
  rw [E9,←pp_map m12 m9 f f_mul]
  exact rank_obs_descends _

theorem plenary_observe(i:ℕ):obs9 (plenary m9 E9 i)=oldObs (plenary m12 E12 i):=by
  rw [E9,←plenary_map m12 m9 f f_mul]
  exact obs_descends _

theorem train5_9:TrainAt m9 weight9 4:=rank_pad m9 weight9 conditions9.rank

theorem no_train4_9:¬TrainAt m9 weight9 3:=by
  rintro ⟨c,hc⟩
  have hz:=congrArg rankObs9 (hc E9)
  simp only [map_add,map_sum,map_smul,map_zero] at hz
  have hs:∑i∈Finset.range 3,(c i*(weight9 E9)^(3-i)) • rankObs9 (pp m9 E9 i)=0:=by
    apply Finset.sum_eq_zero
    intro i hi
    rw [pp_observe,rank_before i (Finset.mem_range.mp hi),smul_zero]
  rw [hs,add_zero,pp_observe] at hz
  exact rank_third_nonzero hz

theorem exact_principal5:TrainAt m9 weight9 4∧∀r<4,¬TrainAt m9 weight9 r:=by
  refine ⟨train5_9,?_⟩
  intro r hr ht
  obtain ⟨k,hk⟩:=Nat.exists_eq_add_of_le (show r≤3 by omega)
  apply no_train4_9
  rw [hk]
  clear hk
  induction k with
  | zero=>simpa using ht
  | succ k ih=>exact train_succ m9 weight9 ih

theorem plenary_observe_eq(i:ℕ)(t:ℚ)
    (h:P10SharpField.obs3 (plenary (P10SharpField.m (1:ℚ)) P10SharpField.E i)=t):
    obs9 (plenary m9 E9 i)=t:=
  (plenary_observe i).trans h

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem no_plenary9:¬PlenaryAt m9 weight9 9:=by
  rintro ⟨c,hc⟩
  have hz:=congrArg obs9 (hc E9 conditions9.split.weightE)
  simp only [map_add,map_sum,map_smul,map_zero] at hz
  have hs:∑i∈Finset.range 9,c i • obs9 (plenary m9 E9 i)=0:=by
    apply Finset.sum_eq_zero
    intro i hi
    rw [plenary_observe,P10SharpField.obs3_before (by norm_num : (2:ℚ)≠0) i (Finset.mem_range.mp hi),smul_zero]
  have hlast:obs9 (plenary m9 E9 9)=(229554758025216:ℚ):=
    plenary_observe_eq 9 229554758025216 (P10SharpField.obs3_ninth (K:=ℚ) (by norm_num))
  rw [hs,add_zero] at hz
  exact (by norm_num : (229554758025216:ℚ)≠0) (hlast.symm.trans hz)

theorem upper10:PlenaryAt m9 weight9 10:=
  P10NativeGuardOriginal.original_plenary_rank_at_most_ten m9 weight9 E9 n9 S9 conditions9
    (by norm_num) (by norm_num) ⟨p9,p9_idempotent.1,p9_idempotent.2⟩

theorem exact_plenary10:IsLeast {r:ℕ|PlenaryAt m9 weight9 r} 10:=by
  refine ⟨upper10,?_⟩
  intro r hr
  by_contra h
  obtain ⟨k,hk⟩:=Nat.exists_eq_add_of_le (show r≤9 by omega)
  have hp:PlenaryAt m9 weight9 (r+k):=by
    clear hk
    induction k with
    | zero=>simpa using hr
    | succ k ih=>exact plenary_succ m9 weight9 conditions9.baric ih
  exact no_plenary9 (Eq.mp (congrArg (fun t:ℕ=>PlenaryAt m9 weight9 t) hk.symm) hp)

/-- Actual explicit-coordinate proposal; rank and dimension are both
asserted natively so neither relies on a numerical rank oracle. -/
theorem sharp10_in_dimension11:
    Module.finrank ℚ V9=11 ∧ Conditions m9 weight9 E9 n9 S9 ∧
    (∃ p:V9,weight9 p=1∧m9 p p=p) ∧
    TrainAt m9 weight9 4 ∧ (∀r<4,¬TrainAt m9 weight9 r) ∧
    IsLeast {r:ℕ|PlenaryAt m9 weight9 r} 10:=
  ⟨dim11,conditions9,⟨p9,p9_idempotent.1,p9_idempotent.2⟩,
    exact_principal5.1,exact_principal5.2,exact_plenary10⟩

#print axioms dim11
#print axioms conditions9
#print axioms exact_principal5
#print axioms exact_plenary10
#print axioms sharp10_in_dimension11
end P10SharpQuotient
