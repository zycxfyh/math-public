import P062FeedbackCommon

/-! P062 case 52a3a198e80ba892bee41422: genuine dense graph
common neighborhood with exact integer 4q constant. No historical modules. -/
namespace WildRamseyIndependentFeedbackSpec
open Classical
open scoped BigOperators
noncomputable section

theorem density_floor_bounds (q N s : ℕ) (hq : 2 ≤ q) (hs : 0 < s)
    (hN : 4*s*q+2 ≤ N) :
    let D := (N-1)/(2*q)
    s ≤ D ∧ N ≤ 4*q*(D-s+1) ∧ 2*q*D ≤ N-1 := by
  dsimp only
  let D := (N-1)/(2*q)
  let b := D-s+1
  have hqpos : 0 < 2*q := by omega
  have hsq : 4*s*q = 2*(s*(2*q)) := by ac_rfl
  rw [hsq] at hN
  have hsmul : s*(2*q) ≤ N-1 := by omega
  have hsD : s ≤ D := (Nat.le_div_iff_mul_le hqpos).mpr hsmul
  have hd : 2*q*D ≤ N-1 := by
    have h := Nat.div_mul_le_self (N-1) (2*q)
    change D*(2*q) ≤ N-1 at h
    simpa only [Nat.mul_comm D (2*q)] using h
  have hceil : N ≤ (D+1)*(2*q) := by
    have h := (Nat.div_lt_iff_lt_mul hqpos).mp (show (N-1)/(2*q) < D+1 by
      change D < D+1
      omega)
    omega
  have hsadd : D+1 = b+s := by dsimp [b]; omega
  rw [hsadd, Nat.add_mul] at hceil
  have hb : N ≤ 4*q*b := by
    rw [show 4*q*b = 2*(b*(2*q)) by ac_rfl]
    omega
  exact ⟨hsD,hb,hd⟩

theorem dense_graph_common (q N s : ℕ) (A : SimpleGraph (Fin N))
    (hq : 2 ≤ q) (hs : 0 < s) (hN : 4*s*q+2 ≤ N)
    (hdense : N*(N-1) ≤ q*degreeSum A Finset.univ) :
    ∃ P : Finset (Fin N), P.card = s ∧
      N ≤ (4*q)^s*(common A Finset.univ P).card := by
  classical
  let D := (N-1)/(2*q)
  let b := D-s+1
  obtain ⟨hSD,hb,hd⟩ := density_floor_bounds q N s hq hs hN
  change s ≤ D at hSD
  change N ≤ 4*q*b at hb
  change 2*q*D ≤ N-1 at hd
  have hD : 0 < D := hs.trans_le hSD
  have hnp : 0 < N := by omega
  have hU : (Finset.univ : Finset (Fin N)).Nonempty :=
    ⟨⟨0,hnp⟩,Finset.mem_univ _⟩
  have hdense' : 2*D*(Finset.univ : Finset (Fin N)).card ≤ degreeSum A Finset.univ := by
    have hscaled : q*(2*D*N) ≤ q*degreeSum A Finset.univ := by
      calc
        _ = N*(2*q*D) := by ac_rfl
        _ ≤ N*(N-1) := Nat.mul_le_mul_left N hd
        _ ≤ _ := hdense
    simpa using Nat.le_of_mul_le_mul_left hscaled (show 0 < q by omega)
  obtain ⟨H,hHU,hH,hmin⟩ := dense_induced (X := Fin N) A Finset.univ D hU hD hdense'
  obtain ⟨P,hPH,hP,hpow⟩ := common_power (X := Fin N) A H D s hH hs hSD hmin
  change b^s ≤ H.card^(s-1)*(common A H P).card at hpow
  have hcard : H.card ≤ N := by
    simpa using Finset.card_le_card hHU
  have hTsub : common A H P ⊆ common A (Finset.univ : Finset (Fin N)) P := by
    intro x hx
    simp only [common, Finset.mem_filter] at hx ⊢
    exact ⟨Finset.mem_univ _, hx.2⟩
  have hT := Finset.card_le_card hTsub
  have hpowN : N^s ≤ (4*q)^s*(N^(s-1)*(common A Finset.univ P).card) := by
    calc
      _ ≤ (4*q*b)^s := Nat.pow_le_pow_left hb _
      _ = (4*q)^s*b^s := by rw [mul_pow]
      _ ≤ (4*q)^s*(H.card^(s-1)*(common A H P).card) :=
        Nat.mul_le_mul_left _ hpow
      _ ≤ _ := Nat.mul_le_mul_left _
        (Nat.mul_le_mul (Nat.pow_le_pow_left hcard _) hT)
  have hex : N^s = N^(s-1)*N := by
    conv_lhs => rw [show s = s-1+1 by omega,pow_succ]
  rw [hex] at hpowN
  have hfinal : N^(s-1)*N ≤ N^(s-1)*((4*q)^s*(common A Finset.univ P).card) := by
    calc
      _ ≤ _ := hpowN
      _ = _ := by ac_rfl
  exact ⟨P,hP,Nat.le_of_mul_le_mul_left hfinal (Nat.pow_pos hnp)⟩

#print axioms density_floor_bounds
#print axioms dense_graph_common
end
end WildRamseyIndependentFeedbackSpec
