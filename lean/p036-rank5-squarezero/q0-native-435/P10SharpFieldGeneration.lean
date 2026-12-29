import P10SharpFieldGenTable

noncomputable section
namespace P10SharpField
open Q0Native
open scoped BigOperators
variable {K:Type*}[Field K]
local notation "W"=>WSpace K
local notation "V"=>VSpace K

theorem scale_mem(U:Submodule K V)(a:K)(ha:a≠0)(x:V)(h:a • x∈U):x∈U:=by
  have h':=U.smul_mem a⁻¹ h
  simpa only [smul_smul,inv_mul_cancel₀ ha,one_smul] using h'

theorem generated(c:K)(hTwo:(2:K)≠0)(hc:c≠0):OriginalGenerated (m c) E:=by
  intro U hE hm
  have hg:g c∈U:=by rw [←gen_defect c hTwo];exact U.sub_mem (hm E hE E hE) hE
  have hFour:(4:K)≠0:=by rw [show (4:K)=2*2 by ring];exact mul_ne_zero hTwo hTwo
  have hw:liftW wprime∈U:=by
    apply scale_mem U (4*c^2) (mul_ne_zero hFour (pow_ne_zero _ hc))
    rw [←gen_w c]
    exact hm (g c) hg (g c) hg
  have hv:liftW vprime2∈U:=by
    apply scale_mem U c hc
    rw [←gen_v c hTwo]
    exact U.sub_mem (U.sub_mem (hm E hE (g c) hg) (U.smul_mem _ hg)) (U.smul_mem _ hw)
  have hA(z:W)(hz:liftW z∈U):liftW (A z)∈U:=by
    apply scale_mem U (2*c^2) (mul_ne_zero hTwo (pow_ne_zero _ hc))
    rw [←g_action c]
    exact hm (g c) hg (liftW z) hz
  have hJ(z:W)(hz:liftW z∈U):liftW (J z)∈U:=by
    apply scale_mem U c hc
    rw [←E_action c]
    exact U.sub_mem (U.sub_mem (hm E hE (liftW z) hz) (U.smul_mem _ hz)) (U.smul_mem _ (hA z hz))
  have hSeed(i:Fin 12):liftW (seed i)∈U:=by
    fin_cases i
    · change liftW (vprime2)∈U
      exact hv
    · change liftW (wprime)∈U
      exact hw
    · change liftW (J (vprime2))∈U
      exact hJ _ (hv)
    · change liftW (J (wprime))∈U
      exact hJ _ (hw)
    · change liftW (A (vprime2))∈U
      exact hA _ (hv)
    · change liftW (A (wprime))∈U
      exact hA _ (hw)
    · change liftW (J (J (vprime2)))∈U
      exact hJ _ (hJ _ (hv))
    · change liftW (J (J (wprime)))∈U
      exact hJ _ (hJ _ (hw))
    · change liftW (J (A (vprime2)))∈U
      exact hJ _ (hA _ (hv))
    · change liftW (J (A (wprime)))∈U
      exact hJ _ (hA _ (hw))
    · change liftW (A (J (wprime)))∈U
      exact hA _ (hJ _ (hw))
    · change liftW (J (A (J (wprime))))∈U
      exact hJ _ (hA _ (hJ _ (hw)))
  have hBasis(i:Fin 12):liftW (eu i)∈U:=by
    apply scale_mem U 2 hTwo
    rw [←map_smul]
    fin_cases i
    · change liftW ((2:K) • eu (0:Fin 12))∈U
      rw [basis_eq_0]
      simp only [map_add,map_smul]
      exact U.smul_mem (2:K) (hSeed 11)
    · change liftW ((2:K) • eu (1:Fin 12))∈U
      rw [basis_eq_1]
      simp only [map_add,map_smul]
      exact U.add_mem (U.add_mem (U.smul_mem (5:K) (hSeed 6)) (U.smul_mem (-2:K) (hSeed 9))) (U.smul_mem (-2:K) (hSeed 10))
    · change liftW ((2:K) • eu (2:Fin 12))∈U
      rw [basis_eq_2]
      simp only [map_add,map_smul]
      exact U.add_mem (U.smul_mem (2:K) (hSeed 10)) (U.smul_mem (-4:K) (hSeed 11))
    · change liftW ((2:K) • eu (3:Fin 12))∈U
      rw [basis_eq_3]
      simp only [map_add,map_smul]
      exact U.add_mem (U.add_mem (U.smul_mem (2:K) (hSeed 6)) (U.smul_mem (1:K) (hSeed 8))) (U.smul_mem (-3:K) (hSeed 11))
    · change liftW ((2:K) • eu (4:Fin 12))∈U
      rw [basis_eq_4]
      simp only [map_add,map_smul]
      exact U.add_mem (U.add_mem (U.smul_mem (-4:K) (hSeed 6)) (U.smul_mem (2:K) (hSeed 9))) (U.smul_mem (4:K) (hSeed 11))
    · change liftW ((2:K) • eu (5:Fin 12))∈U
      rw [basis_eq_5]
      simp only [map_add,map_smul]
      exact U.add_mem (U.smul_mem (2:K) (hSeed 6)) (U.smul_mem (2:K) (hSeed 7))
    · change liftW ((2:K) • eu (6:Fin 12))∈U
      rw [basis_eq_6]
      simp only [map_add,map_smul]
      exact U.add_mem (U.add_mem (U.add_mem (U.add_mem (U.add_mem (U.add_mem (U.smul_mem (1:K) (hSeed 4)) (U.smul_mem (9:K) (hSeed 6))) (U.smul_mem (2:K) (hSeed 7))) (U.smul_mem (1:K) (hSeed 8))) (U.smul_mem (-2:K) (hSeed 9))) (U.smul_mem (-3:K) (hSeed 10))) (U.smul_mem (-1:K) (hSeed 11))
    · change liftW ((2:K) • eu (7:Fin 12))∈U
      rw [basis_eq_7]
      simp only [map_add,map_smul]
      exact U.add_mem (U.add_mem (U.add_mem (U.smul_mem (2:K) (hSeed 5)) (U.smul_mem (-10:K) (hSeed 6))) (U.smul_mem (4:K) (hSeed 9))) (U.smul_mem (4:K) (hSeed 10))
    · change liftW ((2:K) • eu (8:Fin 12))∈U
      rw [basis_eq_8]
      simp only [map_add,map_smul]
      exact U.add_mem (U.add_mem (U.add_mem (U.add_mem (U.add_mem (U.smul_mem (1:K) (hSeed 2)) (U.smul_mem (-1:K) (hSeed 6))) (U.smul_mem (-1:K) (hSeed 7))) (U.smul_mem (1:K) (hSeed 8))) (U.smul_mem (1:K) (hSeed 9))) (U.smul_mem (-1:K) (hSeed 11))
    · change liftW ((2:K) • eu (9:Fin 12))∈U
      rw [basis_eq_9]
      simp only [map_add,map_smul]
      exact U.add_mem (U.add_mem (U.add_mem (U.smul_mem (2:K) (hSeed 3)) (U.smul_mem (-2:K) (hSeed 8))) (U.smul_mem (-2:K) (hSeed 9))) (U.smul_mem (2:K) (hSeed 11))
    · change liftW ((2:K) • eu (10:Fin 12))∈U
      rw [basis_eq_10]
      simp only [map_add,map_smul]
      exact U.add_mem (U.add_mem (U.add_mem (U.add_mem (U.add_mem (U.add_mem (U.add_mem (U.add_mem (U.add_mem (U.smul_mem (1:K) (hSeed 0)) (U.smul_mem (-1:K) (hSeed 2))) (U.smul_mem (-1:K) (hSeed 3))) (U.smul_mem (1:K) (hSeed 4))) (U.smul_mem (1:K) (hSeed 5))) (U.smul_mem (5:K) (hSeed 6))) (U.smul_mem (3:K) (hSeed 7))) (U.smul_mem (1:K) (hSeed 8))) (U.smul_mem (-1:K) (hSeed 10))) (U.smul_mem (-1:K) (hSeed 11))
    · change liftW ((2:K) • eu (11:Fin 12))∈U
      rw [basis_eq_11]
      simp only [map_add,map_smul]
      exact U.add_mem (U.add_mem (U.add_mem (U.add_mem (U.add_mem (U.add_mem (U.add_mem (U.smul_mem (2:K) (hSeed 1)) (U.smul_mem (-2:K) (hSeed 4))) (U.smul_mem (-2:K) (hSeed 5))) (U.smul_mem (-8:K) (hSeed 6))) (U.smul_mem (-4:K) (hSeed 7))) (U.smul_mem (-2:K) (hSeed 8))) (U.smul_mem (2:K) (hSeed 10))) (U.smul_mem (2:K) (hSeed 11))
  have hW(z:W):liftW z∈U:=by
    rw [W_expand z,map_sum]
    exact U.sum_mem (fun i _=>by rw [map_smul];exact U.smul_mem _ (hBasis i))
  have hn:n0∈U:=by
    apply scale_mem U (2*c) (mul_ne_zero hTwo hc)
    have he:(2*c) • n0=g c-(2:K) • liftW v-liftW w:=by
      apply Prod.ext
      · norm_num [n0,g,liftW]
      · apply Prod.ext
        · norm_num [n0,g,liftW]
        · funext i;fin_cases i <;> norm_num [n0,g,liftW,v,w,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] <;> ring
    rw [he]
    exact U.sub_mem (U.sub_mem hg (U.smul_mem _ (hW v))) (hW w)
  have hp:p∈U:=by
    have he:(p:V)=E-n0:=by unfold E;abel
    rw [he];exact U.sub_mem hE hn
  apply top_unique
  intro x hx
  rw [V_expand x]
  exact U.add_mem (U.add_mem (U.smul_mem _ hp) (U.smul_mem _ hn)) (hW x.2.2)

#print axioms generated
end P10SharpField
