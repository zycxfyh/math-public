/- Strictness for nonconstant lists and the literal original Fin n equality classification.
Uses the existing energy estimate and strict last block; no new proof of the old inequality. -/
import OPGComplexProductStrictBlock

open scoped BigOperators
namespace OPGComplexProduct

theorem list_half_strict (ys : List ℂ) (hlen : 3 ≤ ys.length)
    (hu : ∀ z ∈ ys, ‖z‖ ≤ 1) (hd : ∃ z ∈ ys, z ≠ mean ys) :
    ‖ys.prod-(mean ys)^ys.length‖ < variance ys (mean ys)/2 := by
  have hm0 := nonconstant_mean_inside ys hu hd
  obtain ⟨z,hz,hne⟩ := hd
  have hv0 := variance_positive_of_mem_ne hz hne
  cases ys with
  | nil => simp at hlen
  | cons x xs =>
    let m := mean (x::xs)
    let a := mean xs
    have hm : ‖m‖ < 1 := hm0
    have hv : 0 < variance (x::xs) m := hv0
    have hk : 2 ≤ xs.length := by
      simp only [List.length_cons] at hlen
      omega
    have hx := hu x (by simp)
    have ht : ∀ z ∈ xs, ‖z‖ ≤ 1 := fun z hz => hu z (by simp [hz])
    have ha : ‖a‖ ≤ 1 := mean_norm_le_one xs ht
    have hA : xs.sum = (xs.length:ℂ)*a := sum_eq_length_mean xs
    have htail := energy_bound xs a ht ha hA
    have hs : x+(xs.length:ℂ)*a = ((xs.length:ℂ)+1)*m := by
      simpa only [List.sum_cons,List.length_cons,Nat.cast_succ,hA] using sum_eq_length_mean (x::xs)
    have hx_res : x = residual xs.length a m := by
      calc
        x = ((xs.length:ℂ)+1)*m-(xs.length:ℂ)*a := eq_sub_of_add_eq hs
        _ = residual xs.length a m := by unfold residual; ring
    change ‖(x::xs).prod-m^(x::xs).length‖ < variance (x::xs) m/2
    have hV := variance_at_mean (x::xs)
    change variance (x::xs) m = energy (x::xs) - ((x::xs).length:ℝ)*Complex.normSq m at hV
    rw [hV] at hv ⊢
    by_cases he : a=m
    · have hxm : x=m := by rw [hx_res,he]; simp [residual]
      have ht' : ‖xs.prod-m^xs.length‖ ≤
          (energy xs-(xs.length:ℝ)*Complex.normSq m)/2 := by simpa only [he] using htail
      have hv' : 0 < energy xs-(xs.length:ℝ)*Complex.normSq m := by
        have H := hv
        rw [energy_cons,hxm,List.length_cons,Nat.cast_succ] at H
        linarith only [H]
      have hb : 0 < (energy xs-(xs.length:ℝ)*Complex.normSq m)/2 := by linarith
      calc
        _ = ‖m*(xs.prod-m^xs.length)‖ := by
          rw [List.prod_cons,List.length_cons,hxm,pow_succ']
          congr 1 <;> ring
        _ < (energy xs-(xs.length:ℝ)*Complex.normSq m)/2 :=
          norm_mul_lt_pos_bound hm hb ht'
        _ = _ := by rw [energy_cons,hxm,List.length_cons,Nat.cast_succ]; ring
    · have hb := block_energy_strict xs.length a m hk ha hm he
      rw [← hx_res] at hb
      rw [List.prod_cons,List.length_cons,energy_cons]
      have e : x*xs.prod-m^(xs.length+1) =
          x*(xs.prod-a^xs.length)+(a^xs.length*x-m^(xs.length+1)) := by ring
      rw [e]
      calc
        _ ≤ ‖x*(xs.prod-a^xs.length)‖ + ‖a^xs.length*x-m^(xs.length+1)‖ := norm_add_le _ _
        _ < (energy xs-(xs.length:ℝ)*Complex.normSq a)/2 +
            ((xs.length:ℝ)*Complex.normSq a+Complex.normSq x-
              ((xs.length+1:ℕ):ℝ)*Complex.normSq m)/2 :=
          add_lt_add_of_le_of_lt ((norm_mul_le_right hx _).trans htail) hb
        _ = _ := by ring

theorem fin_half_strict {n : ℕ} (hn : 3 ≤ n) (z : Fin n → ℂ)
    (hu : ∀ i, ‖z i‖ ≤ 1) (hd : ∃ i, z i ≠ finMean z) :
    ‖(∏ i, z i)-(finMean z)^n‖ < (∑ i, ‖z i-finMean z‖^2)/2 := by
  have hm : mean (List.ofFn z) = finMean z := by
    simp only [mean,finMean,Fin.sum_ofFn,List.length_ofFn]
  obtain ⟨i,hi⟩ := hd
  have hmismatch : ∃ a ∈ List.ofFn z, a ≠ mean (List.ofFn z) :=
    ⟨z i,(List.mem_ofFn' z (z i)).mpr ⟨i,rfl⟩,by rw [hm]; exact hi⟩
  have H := list_half_strict (List.ofFn z) (by simpa using hn)
    (List.forall_mem_ofFn_iff.mpr hu) hmismatch
  simpa only [mean,variance,finMean,Fin.prod_ofFn,Fin.sum_ofFn,List.length_ofFn,
    List.map_ofFn,Function.comp_apply,Complex.normSq_eq_norm_sq] using H

theorem equality_iff_all_mean {n : ℕ} (hn : 3 ≤ n) (z : Fin n → ℂ)
    (hu : ∀ i, ‖z i‖ ≤ 1) :
    ‖(∏ i, z i)-(finMean z)^n‖ = (∑ i, ‖z i-finMean z‖^2)/2 ↔
      ∀ i, z i=finMean z := by
  constructor
  · intro H i
    by_contra hi
    exact (ne_of_lt (fin_half_strict hn z hu ⟨i,hi⟩)) H
  · intro h
    have hprod : (∏ i, z i) = (finMean z)^n := by
      calc
        _ = ∏ _ : Fin n, finMean z := Finset.prod_congr rfl (fun i _ => h i)
        _ = _ := Fin.prod_const _ _
    simp [hprod,h]

end OPGComplexProduct
