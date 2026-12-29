import ProfileOuterPrimary
import ProfileOuterTrim
import ProfileGeneralKArgmaxBridge

open scoped BigOperators
open SimpleGraph
namespace SparsePartition.RealPower
noncomputable section

lemma outer_singleton_cost {k m a : ℕ} {p : ℝ} {x : Fin k→ℕ}
    (hp : 1≤p) (hx : outerSingletonShape a x) : cost m p x=F m p a := by
  classical
  obtain ⟨j,hj,hzero⟩ := hx
  have hf : (∑ i∈(Finset.univ : Finset (Fin k)).erase j,F m p (x i))=0 := by
    apply Finset.sum_eq_zero
    intro i hi
    rw [hzero i (Finset.mem_erase.mp hi).1,Nat.cast_zero,zero_cost hp]
  have hs := Finset.sum_erase_add (Finset.univ : Finset (Fin k))
    (fun i=>F m p (x i)) (Finset.mem_univ j)
  rw [hf,hj,zero_add] at hs
  exact hs.symm

lemma outer_singleton_realized {k m a : ℕ} (hk : 0<k) (ha : a≤m) :
    ∃ x : Fin k→ℕ, feasible m a x ∧ outerSingletonShape a x := by
  classical
  let j : Fin k := ⟨0,hk⟩
  let x : Fin k→ℕ := fun i=>if i=j then a else 0
  refine ⟨x,⟨?_,?_⟩,j,by simp [x],?_⟩
  · intro i
    by_cases h : i=j <;> simp [x,h,ha]
  · simp [x]
  · intro i hi; simp [x,hi]

lemma outer_singleton_of_one_mass {k a : ℕ} {x : Fin k→ℕ}
    (hx : ∑ i,x i=a) {j : Fin k} (hj : x j=a) : outerSingletonShape a x := by
  classical
  refine ⟨j,hj,?_⟩
  have hs := Finset.sum_erase_add (Finset.univ : Finset (Fin k)) x (Finset.mem_univ j)
  rw [hx,hj] at hs
  have hz : ∑ i∈(Finset.univ : Finset (Fin k)).erase j,x i=0 := by omega
  intro i hi
  have hle := Finset.single_le_sum (fun l _=>Nat.zero_le (x l))
    (Finset.mem_erase.mpr ⟨hi,Finset.mem_univ i⟩)
  rw [hz] at hle
  omega

lemma outer_zero_shape {k m : ℕ} (hk : 0<k) {x : Fin k→ℕ}
    (hx : feasible m 0 x) : outerSingletonShape 0 x := by
  classical
  refine outer_singleton_of_one_mass hx.2 (j:=⟨0,hk⟩) ?_
  have H := Finset.single_le_sum (fun i _=>Nat.zero_le (x i))
    (Finset.mem_univ (⟨0,hk⟩ : Fin k))
  rw [hx.2] at H
  omega

/-- Complement orientation of an actual ordinary optimiser in outer mass
has exactly one residual slot, including a=m. -/
lemma outer_complement_singleton {k m a : ℕ} {p : ℝ} {x : Fin k→ℕ}
    (hm : 0<m) (hk : 0<k) (hp : 1≤p) (ha0 : 0<a) (ha : a≤m)
    (hx : costOnlyMinimal m a p x) (hlo : lowForm m (complement m x)) :
    outerSingletonShape a x := by
  classical
  let y := complement m x
  have hy : costOnlyMinimal m (k*m-a) p y := by
    simpa [y] using costOnly_complement hx
  have hcount := costOnly_full_count hm hp hy hlo
  have hkm : m≤k*m := by simpa using Nat.mul_le_mul_right m hk
  have hmass : k*m-a=(k-1)*m+(m-a) := by rw [Nat.sub_mul]; omega
  have hd : (k*m-a)/m=k-1 := div_exact hm (by omega : m-a<m) hmass
  rw [hd] at hcount
  have hC : (lowSet m y).card=1 := by
    have H : (lowSet m y).card≤k := by simpa using Finset.card_le_univ (lowSet m y)
    omega
  obtain ⟨j,hj⟩ := Finset.card_eq_one.mp hC
  have hzero (i : Fin k) (hi : i≠j) : x i=0 := by
    have hn : i∉lowSet m y := by rw [hj]; simpa using hi
    have hF : y i=m := by
      by_contra! h; exact hn (mem_lowSet.mpr h)
    change m-x i=m at hF
    have H := hx.1.1 i
    omega
  have hs := Finset.sum_erase_add (Finset.univ : Finset (Fin k)) x (Finset.mem_univ j)
  have hz : ∑ i∈(Finset.univ : Finset (Fin k)).erase j,x i=0 := by
    apply Finset.sum_eq_zero
    intro i hi; exact hzero i (Finset.mem_erase.mp hi).1
  rw [hz,zero_add,hx.1.2] at hs
  exact ⟨j,hs,hzero⟩

lemma outer_full_singleton {k m : ℕ} {p : ℝ} {x : Fin k→ℕ}
    (hm : 0<m) (hk : 0<k) (hp : 1≤p) (hx : costOnlyMinimal m m p x) :
    outerSingletonShape m x := by
  classical
  obtain ⟨y,hy,hys⟩ := outer_singleton_realized hk (le_rfl : m≤m)
  have hzero : cost m p y=0 := by rw [outer_singleton_cost hp hys,full_cost m hp]
  have hmin := hx.2 y hy
  rw [hzero] at hmin
  have hall (i : Fin k) : x i=0 ∨ x i=m := by
    by_contra! hi
    have hh : 0<g m (x i) := by
      unfold g
      exact mul_pos (by exact_mod_cast Nat.pos_of_ne_zero hi.1)
        (sub_pos.mpr (by exact_mod_cast lt_of_le_of_ne (hx.1.1 i) hi.2))
    have hF : 0<F m p (x i) := Real.rpow_pos_of_pos hh _
    have hterm : F m p (x i)≤cost m p x := by
      unfold cost
      exact Finset.single_le_sum (fun j _=>general_cost_nonneg (hx.1.1 j)) (Finset.mem_univ i)
    linarith
  have hn : ∃ i, x i=m := by
    by_contra! hn
    have hZ : ∀ i, x i=0 := fun i=>(hall i).resolve_right (hn i)
    have hs := hx.1.2
    simp [hZ] at hs
    omega
  obtain ⟨j,hj⟩ := hn
  exact outer_singleton_of_one_mass hx.1.2 hj

lemma outer_no_full_slot {k m a : ℕ} {x : Fin k→ℕ} (ha : a<m) (hx : feasible m a x) :
    lowForm m x → ∀ i, 2*x i≤m := by
  classical
  intro h i
  have hi : x i≤a := by
    rw [←hx.2]
    exact Finset.single_le_sum (fun j _=>Nat.zero_le (x j)) (Finset.mem_univ i)
  exact (h i).resolve_left (by omega)

lemma outer_ordinary_iff_of_shapes {k m a : ℕ} {p : ℝ}
    (hk : 0<k) (hm : 0<m) (hp : 1≤p)
    (hvalue : minimumValue p k m a=some (generalOuterScore p k m a))
    (hshapes : ∀ x : Fin k→ℕ, costOnlyMinimal m a p x →
      outerRoundedShape a x ∨ outerSingletonShape a x) :
    ∀ x : Fin k→ℕ, feasible m a x →
      (costOnlyMinimal m a p x ↔
        (outerRoundedShape a x ∧ generalBalancedScore p m k a≤F m p a) ∨
        (outerSingletonShape a x ∧ F m p a≤generalBalancedScore p m k a)) := by
  intro x hx
  constructor
  · intro h
    have hC := Option.some.inj (hvalue.symm.trans ((costOnly_minimum_iff hm hp hx).mp h))
    rcases hshapes x h with hr|hs
    · refine Or.inl ⟨hr,?_⟩
      rw [←outer_rounded_cost hk hx hr,←hC]
      exact min_le_right _ _
    · refine Or.inr ⟨hs,?_⟩
      rw [←outer_singleton_cost hp hs,←hC]
      exact min_le_left _ _
  · intro h
    apply (costOnly_minimum_iff hm hp hx).mpr
    rcases h with ⟨hr,hb⟩|⟨hs,hf⟩
    · rw [outer_rounded_cost hk hx hr]
      exact hvalue.trans (congrArg some (show generalOuterScore p k m a=generalBalancedScore p m k a from min_eq_left hb))
    · rw [outer_singleton_cost hp hs]
      exact hvalue.trans (congrArg some (show generalOuterScore p k m a=F m p a from min_eq_right hf))

/-- Whole outer interval exact ordinary minima, including beyond the
existing grid cutoff. No middle-shore maximum gap is assumed. -/
theorem outer_all_quota_cutoff {p v h : ℝ} {k m a q : ℕ}
    (hp : 3≤p) (hk : 4≤k) (hm : 2≤m) (ha : a≤m)
    (hT : k*q<m) (hmid : m/2≤k*q) (hq : 2*q≤m)
    (hqv : (q:ℝ)/m≤v) (hv : v≤quarter) (hvh : v≤h)
    (hh : h≤half) (hend : tangent p v h≤F 1 p h)
    (hlarge : (k:ℝ)*F 1 p v<F 1 p h)
    (hterminal : F m p (k*q:ℕ)≤generalBalancedScore p m k (k*q)) :
    minimumValue p k m a=some (generalOuterScore p k m a) ∧
      ∀ x : Fin k→ℕ, feasible m a x →
        (costOnlyMinimal m a p x ↔
          (outerRoundedShape a x ∧ generalBalancedScore p m k a≤F m p a) ∨
          (outerSingletonShape a x ∧ F m p a≤generalBalancedScore p m k a)) := by
  have hp1 : 1≤p := by linarith
  have hm0 : 0<m := by omega
  have hk0 : 0<k := by omega
  have hkm : m≤k*m := by simpa using Nat.mul_le_mul_right m hk0
  have hcutval (b : ℕ) (hb : b≤k*q) :=
    general_outer_minimum hp (by omega : 2≤k) hm0 hb (by omega : b<m)
      hq hqv hv hvh hh hend hlarge
  have hterm : minimumValue p k m (k*q)=some (F m p (k*q:ℕ)) := by
    exact (hcutval (k*q) le_rfl).trans (congrArg some
      (show generalOuterScore p k m (k*q)=F m p (k*q:ℕ) from min_eq_right hterminal))
  by_cases hsmall : a≤k*q
  · have hv := hcutval a hsmall
    refine ⟨hv,outer_ordinary_iff_of_shapes hk0 hm0 hp1 hv ?_⟩
    intro x hx
    by_cases ha0 : a=0
    · subst a; exact Or.inr (outer_zero_shape hk0 hx.1)
    rcases costOnly_low_orientation hp1 hx with hlo|hlo
    · left
      have hcost := Option.some.inj (hv.symm.trans ((costOnly_minimum_iff hm0 hp1 hx.1).mp hx))
      have hb : cost m p x≤generalBalancedScore p m k a := by
        rw [←hcost]; exact min_le_left _ _
      exact outer_primary_rounded hp hk0 hm0 hsmall hq hqv ‹v≤quarter› hvh hh hend hlarge hx.1
        (outer_no_full_slot (by omega : a<m) hx.1 hlo) hb
    · exact Or.inr (outer_complement_singleton hm0 hk0 hp1 (by omega) ha hx hlo)
  · have hTa : k*q<a := by omega
    have hmhalf : m≤k*(m/2) := by
      have H := Nat.mul_le_mul_right (m/2) hk
      omega
    have hBstrict := general_balanced_strict_of_step (p:=p) (k:=k) (q:=m/2)
      hp hk0 (by omega : 2*(m/2)≤m)
      (fun b _=>general_argmax_increment hk0) (k*q) a hTa (ha.trans hmhalf)
    have hF := single_high_anti (m:=m) (a:=k*q) (b:=a) hp1 hmid hTa.le ha
    have hStrict : F m p a<generalBalancedScore p m k a := hF.trans_lt (hterminal.trans_lt hBstrict)
    have hshapes (x : Fin k→ℕ) (hx : costOnlyMinimal m a p x) : outerSingletonShape a x := by
      by_cases ham : a=m
      · subst a; exact outer_full_singleton hm0 hk0 hp1 hx
      · rcases costOnly_low_orientation hp1 hx with hlo|hlo
        · exact False.elim ((outer_no_primary_beyond hm0 hp1 hmid hTa
            (by omega : a<m) hterm hx) hlo)
        · exact outer_complement_singleton hm0 hk0 hp1 (by omega) ha hx hlo
    obtain ⟨c,_,_,⟨x,hx,hxc⟩,hall⟩ := exact_minimum hm0 hp1 (ha.trans hkm)
    have hopt : costOnlyMinimal m a p x := ⟨hx,by intro y hy; rw [hxc]; exact hall _ hy⟩
    have hvalue := (costOnly_minimum_iff hm0 hp1 hx).mp hopt
    rw [outer_singleton_cost hp1 (hshapes x hopt)] at hvalue
    have hv : minimumValue p k m a=some (generalOuterScore p k m a) := by
      simpa [generalOuterScore,min_eq_right hStrict.le] using hvalue
    exact ⟨hv,outer_ordinary_iff_of_shapes hk0 hm0 hp1 hv (fun x h=>Or.inr (hshapes x h))⟩

theorem outer_all_ordinary_eventual {k : ℕ} {p : ℝ} (hk : 4≤k) (hp : 3≤p) :
    ∃ N : ℕ, 2≤N ∧ ∀ m≥N, ∀ a≤m,
      minimumValue p k m a=some (generalOuterScore p k m a) ∧
        ∀ x : Fin k→ℕ, feasible m a x →
          (costOnlyMinimal m a p x ↔
            (outerRoundedShape a x ∧ generalBalancedScore p m k a≤F m p a) ∨
            (outerSingletonShape a x ∧ F m p a≤generalBalancedScore p m k a)) := by
  obtain ⟨v,h,huv,hv,hvh,hh,ht,hlarge⟩ := generalK_cutoff_exists
    (show (4:ℝ)≤k by exact_mod_cast hk) hp
  let L := v-generalUnit k p
  have hL : 0<L := sub_pos.mpr huv
  obtain ⟨N,hN⟩ := exists_nat_gt (max (2:ℝ) (1/L))
  have hN2 : 2≤N := by
    have H := (le_max_left (2:ℝ) (1/L)).trans_lt hN
    exact_mod_cast H.le
  refine ⟨N,hN2,?_⟩
  intro m hm a ha
  have hmR : (N:ℝ)≤m := by exact_mod_cast hm
  have hm2 : 2≤m := hN2.trans hm
  have H := ((le_max_right (2:ℝ) (1/L)).trans_lt hN).trans_le hmR
  have hs : 1≤L*(m:ℝ) := by
    have HH := (div_lt_iff₀ hL).mp H
    nlinarith only [HH]
  obtain ⟨q,hT,hq,_,hqv,hmid,hterminal⟩ := general_cutoff_gates hp hk (by omega : 0<m) huv hv hs
  have hvq : v≤quarter := hv.le.trans
    ((div_le_iff₀ (show 0<(k:ℝ)+1 by positivity)).mpr
      (by unfold quarter; linarith [show (4:ℝ)≤k by exact_mod_cast hk]))
  exact outer_all_quota_cutoff hp hk hm2 ha hT hmid hq hqv hvq
    (hv.le.trans hvh.le) hh.le ht.le hlarge hterminal

/-- Original actual balanced vertex maps at every outer shore, not only
the global maximizing shores. -/
theorem outer_all_partitions_eventual {k : ℕ} {p : ℝ} (hk : 4≤k) (hp : 3≤p) :
    ∃ N : ℕ, 2≤N ∧ ∀ m≥N, ∀ a≤m,
      minimumValue p k m a=some (generalOuterScore p k m a) ∧
        ∀ q : Fin a ⊕ Fin (k*m-a)→Fin k, balanced m q →
          ((∀ w : Fin a ⊕ Fin (k*m-a)→Fin k, balanced m w →
            graphCost p (completeBipartiteGraph (Fin a) (Fin (k*m-a))) q≤
              graphCost p (completeBipartiteGraph (Fin a) (Fin (k*m-a))) w) ↔
            (outerRoundedShape a (leftCount q) ∧ generalBalancedScore p m k a≤F m p a) ∨
            (outerSingletonShape a (leftCount q) ∧ F m p a≤generalBalancedScore p m k a)) := by
  obtain ⟨N,hN,h⟩ := outer_all_ordinary_eventual hk hp
  refine ⟨N,hN,?_⟩
  intro m hm a ha
  obtain ⟨hv,hq⟩ := h m hm a ha
  exact ⟨hv,fun q hq' => outer_graph_all_iff_of_quota hq hq'⟩

#print axioms outer_singleton_cost
#print axioms outer_complement_singleton
#print axioms outer_full_singleton
#print axioms outer_all_quota_cutoff
#print axioms outer_all_ordinary_eventual
#print axioms outer_all_partitions_eventual
end
end SparsePartition.RealPower
