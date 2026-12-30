/- P045 finite aggregate, conditional on the exact geometric area and
   perimeter inequalities; no new claim about arbitrary tilings
   until original inputs and asymptotic accounting are separately linked. -/
import P045AreaPairs
import Mathlib.Data.Finset.Max
namespace P045
open Finset
open scoped BigOperators

theorem all_side_pairs_factor0 (w : ℝ) (A : ℕ→ℝ) (h : Areas w A)
    (i j : ℕ) (hi : 3 ≤ i) (hi' : i < 6) (hj : 6 < j) :
    ((j:ℝ)-6)*Real.sqrt (A i)+(6-(i:ℝ))*Real.sqrt (A j)≥
      (((j:ℝ)-6)+(6-(i:ℝ)))*(factor0*Real.sqrt (A 6)) := by
  by_cases he:i=3
  · subst i
    have hn := triangle_pair_bound w A h j hj
    have hj' : (j:ℝ)>6 := by exact_mod_cast hj
    have hscale : factor0*Real.sqrt (A 6)≤Real.sqrt (A 6) := by
      simpa using mul_le_mul_of_nonneg_right factor0_pos.2 (Real.sqrt_nonneg (A 6))
    have hm := mul_le_mul_of_nonneg_left hscale (show 0≤(j:ℝ)-6+3 by linarith)
    norm_num at hn hm ⊢
    linarith only [hn,hm]
  · have hp := ordinary_pair_bound w A h factor0 factor0_pos.1
      (fun s t hs hss ht ht' _=>factor0_mixed s t hs hss ht ht') i j
      (by omega) hi' hj
    nlinarith only [hp]

theorem all_side_pairs_factor1 (w : ℝ) (A : ℕ→ℝ) (h : Areas w A)
    (hcap : A 6≤9/8*w) (i j : ℕ) (hi : 3 ≤ i) (hi' : i < 6) (hj : 6 < j) :
    ((j:ℝ)-6)*Real.sqrt (A i)+(6-(i:ℝ))*Real.sqrt (A j)≥
      (((j:ℝ)-6)+(6-(i:ℝ)))*(factor1*Real.sqrt (A 6)) := by
  by_cases he:i=3
  · subst i
    have hn := triangle_pair_bound w A h j hj
    have hj' : (j:ℝ)>6 := by exact_mod_cast hj
    have hscale : factor1*Real.sqrt (A 6)≤Real.sqrt (A 6) := by
      simpa using mul_le_mul_of_nonneg_right factor1_pos.2 (Real.sqrt_nonneg (A 6))
    have hm := mul_le_mul_of_nonneg_left hscale (show 0≤(j:ℝ)-6+3 by linarith)
    norm_num at hn hm ⊢
    linarith only [hn,hm]
  · have hp := ordinary_pair_bound w A h factor1 factor1_pos.1
      (fun s t hs hss ht ht' hc=>factor1_mixed s t hs hss ht ht' (hc hcap))
      i j (by omega) hi' hj
    nlinarith only [hp]

/-- Finite affine minorant. Cross-pair inequalities suffice; no pair
   frequencies or side-count distribution are presumed. -/
theorem affine_from_pairs {I : Type*} [Fintype I] (k : I→ℕ) (v : I→ℝ)
    (L : ℝ) (hL : 0≤L) (hv : ∀ i,0≤v i)
    (hlow : ∀ i,k i≤6 → L≤v i)
    (hpairs : ∀ i j,k i<6 → 6<k j →
      ((k j:ℝ)-6)*v i+(6-(k i:ℝ))*v j≥
        (((k j:ℝ)-6)+(6-(k i:ℝ)))*L) :
    ∃ c : ℝ,0≤c ∧ c≤L ∧ ∀ i,L+c*(6-(k i:ℝ))≤v i := by
  classical
  let H := Finset.univ.filter (fun i : I=>6<k i)
  let r : I→ℝ := fun i=>(L-v i)/((k i:ℝ)-6)
  by_cases hH:H.Nonempty
  · obtain ⟨j,hj,hmax⟩ := Finset.exists_max_image H r hH
    have hjk := (Finset.mem_filter.mp hj).2
    have he : 0<(k j:ℝ)-6 := by
      have hh : (6:ℝ)<k j := by exact_mod_cast hjk
      linarith
    have he1 : 1≤(k j:ℝ)-6 := by
      have hh : (7:ℝ)≤k j := by exact_mod_cast (show 7≤k j by omega)
      linarith
    have hr : r j≤L := by
      apply (div_le_iff₀ he).mpr
      have hh := mul_le_mul_of_nonneg_left he1 hL
      nlinarith only [hh,hv j]
    let c := max 0 (r j)
    have hc : 0≤c := le_max_left _ _
    have hc' : c≤L := max_le hL hr
    refine ⟨c,hc,hc',?_⟩
    intro i
    by_cases hi:6<k i
    · have hiH : i∈H := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩
      have hmax' : r i≤c := (hmax i hiH).trans (le_max_right _ _)
      have hd : 0<(k i:ℝ)-6 := by
        have hh : (6:ℝ)<k i := by exact_mod_cast hi
        linarith
      have hh := (div_le_iff₀ hd).mp hmax'
      nlinarith only [hh]
    · have hi' : k i≤6 := by omega
      by_cases heq:k i=6
      · simpa [heq] using hlow i hi'
      · have hi6:k i<6 := by omega
        have hd : 0<6-(k i:ℝ) := by
          have hh : (k i:ℝ)<6 := by exact_mod_cast hi6
          linarith
        have hh := hpairs i j hi6 hjk
        have hri : r j≤(v i-L)/(6-(k i:ℝ)) := by
          dsimp [r]
          apply (div_le_div_iff₀ he hd).mpr
          nlinarith only [hh]
        have hzero : 0≤(v i-L)/(6-(k i:ℝ)) :=
          div_nonneg (sub_nonneg.mpr (hlow i hi')) hd.le
        have hci : c≤(v i-L)/(6-(k i:ℝ)) := max_le hzero hri
        have hbound := (le_div_iff₀ hd).mp hci
        linarith only [hbound]
  · refine ⟨0,le_rfl,hL,?_⟩
    intro i
    have hi : k i≤6 := by
      by_contra! hh
      exact hH ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩⟩
    simpa using hlow i hi

theorem finite_scalar_pair_bound {I : Type*} [Fintype I]
    (w : ℝ) (A : ℕ→ℝ) (h : Areas w A) (q : ℝ) (hq : 0≤q ∧ q≤1)
    (hpair : ∀ (i j : ℕ),3 ≤ i → i < 6 → 6 < j →
        ((j:ℝ)-6)*Real.sqrt (A i)+(6-(i:ℝ))*Real.sqrt (A j)≥
          (((j:ℝ)-6)+(6-(i:ℝ)))*(q*Real.sqrt (A 6)))
    (k : I→ℕ) (hk : ∀ i,3≤k i) (P : I→ℝ)
    (hP : ∀ i,2*Real.sqrt (A (k i))≤P i)
    (E : ℝ) (hE : 0≤E)
    (hsides : (∑ i : I,(k i:ℝ))≤6*(Fintype.card I:ℝ)+E) :
    2*q*Real.sqrt (A 6)*(Fintype.card I:ℝ)-2*q*Real.sqrt (A 6)*E
      ≤ ∑ i : I,P i := by
  classical
  let v : I→ℝ := fun i=>Real.sqrt (A (k i))
  let L := q*Real.sqrt (A 6)
  have hL : 0≤L := mul_nonneg hq.1 (Real.sqrt_nonneg _)
  have hl : ∀ i,k i≤6 → L≤v i := by
    intro i hi
    have ht : q*Real.sqrt (A 6)≤Real.sqrt (A 6) := by
      simpa using mul_le_mul_of_nonneg_right hq.2 (Real.sqrt_nonneg (A 6))
    exact ht.trans (Real.sqrt_le_sqrt (h.low _ (hk i) hi))
  obtain ⟨c,hc,hc',hbound⟩ := affine_from_pairs k v L hL (fun i=>Real.sqrt_nonneg _) hl
    (fun i j hi hj=>hpair (k i) (k j) (hk i) hi hj)
  have hsum : (∑ i : I,(L+c*(6-(k i:ℝ))))≤∑ i : I,v i := by
    exact Finset.sum_le_sum (fun i _=>hbound i)
  have hsum' : (∑ i : I,(L+c*(6-(k i:ℝ))))=
      L*(Fintype.card I:ℝ)+c*(6*(Fintype.card I:ℝ)-(∑ i : I,(k i:ℝ))) := by
    have hconst : (∑ _i : I,L)=L*(Fintype.card I:ℝ) := by simp [mul_comm]
    have hm : (∑ i : I,(c*(6-(k i:ℝ))))=c*(∑ i : I,(6-(k i:ℝ))) := by
      rw [Finset.mul_sum]
    have hs : (∑ i : I,(6-(k i:ℝ)))=6*(Fintype.card I:ℝ)-(∑ i : I,(k i:ℝ)) := by
      rw [Finset.sum_sub_distrib]
      simp [mul_comm]
    rw [Finset.sum_add_distrib,hconst,hm,hs]
  rw [hsum'] at hsum
  have hside : -E≤6*(Fintype.card I:ℝ)-(∑ i : I,(k i:ℝ)) := by linarith
  have h1 := mul_le_mul_of_nonneg_left hside hc
  have h2 := mul_le_mul_of_nonneg_right hc' hE
  have h3 : 2*(∑ i : I,v i)≤∑ i : I,P i := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun i _=>hP i)
  calc
    2*q*Real.sqrt (A 6)*(Fintype.card I:ℝ)-2*q*Real.sqrt (A 6)*E
        = 2*L*(Fintype.card I:ℝ)-2*L*E := by dsimp [L]; ring
    _ ≤ ∑ i : I,P i := by nlinarith only [hsum,h1,h2,h3]

theorem finite_factor0 {I : Type*} [Fintype I] (w : ℝ) (A : ℕ→ℝ) (h : Areas w A)
    (k : I→ℕ) (hk : ∀ i,3≤k i) (P : I→ℝ)
    (hP : ∀ i,2*Real.sqrt (A (k i))≤P i) (E : ℝ) (hE : 0≤E)
    (hsides : (∑ i : I,(k i:ℝ))≤6*(Fintype.card I:ℝ)+E) :
    2*factor0*Real.sqrt (A 6)*(Fintype.card I:ℝ)-2*factor0*Real.sqrt (A 6)*E
      ≤ ∑ i : I,P i :=
  finite_scalar_pair_bound w A h factor0 factor0_pos (all_side_pairs_factor0 w A h)
    k hk P hP E hE hsides

theorem finite_factor1 {I : Type*} [Fintype I] (w : ℝ) (A : ℕ→ℝ) (h : Areas w A)
    (hcap : A 6≤9/8*w)
    (k : I→ℕ) (hk : ∀ i,3≤k i) (P : I→ℝ)
    (hP : ∀ i,2*Real.sqrt (A (k i))≤P i) (E : ℝ) (hE : 0≤E)
    (hsides : (∑ i : I,(k i:ℝ))≤6*(Fintype.card I:ℝ)+E) :
    2*factor1*Real.sqrt (A 6)*(Fintype.card I:ℝ)-2*factor1*Real.sqrt (A 6)*E
      ≤ ∑ i : I,P i :=
  finite_scalar_pair_bound w A h factor1 factor1_pos (all_side_pairs_factor1 w A h hcap)
    k hk P hP E hE hsides

#print axioms all_side_pairs_factor0
#print axioms all_side_pairs_factor1
#print axioms affine_from_pairs
#print axioms finite_factor0
#print axioms finite_factor1
end P045
