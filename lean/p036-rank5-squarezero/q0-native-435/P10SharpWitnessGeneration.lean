import P10SharpWitnessGenTable

noncomputable section
namespace P10SharpWitness
open Q0Native
open scoped BigOperators

theorem generated:OriginalGenerated m E:=by
  intro U hE hm
  have hg:g∈U:=by rw [←gen_defect];exact U.sub_mem (hm E hE E hE) hE
  have hw:liftW wprime∈U:=by
    have h:=hm g hg g hg
    rw [gen_w] at h
    have h':=U.smul_mem (1/4:ℚ) h
    simpa only [smul_smul,show (1/4:ℚ)*4=1 by norm_num,one_smul] using h'
  have hv:liftW vprime2∈U:=by
    rw [←gen_v]
    exact U.sub_mem (U.sub_mem (hm E hE g hg) (U.smul_mem _ hg)) (U.smul_mem _ hw)
  have hA (z:W)(hz:liftW z∈U):liftW (A z)∈U:=by
    have h:=hm g hg (liftW z) hz
    rw [g_action] at h
    have h':=U.smul_mem (1/2:ℚ) h
    simpa only [smul_smul,show (1/2:ℚ)*2=1 by norm_num,one_smul] using h'
  have hJ (z:W)(hz:liftW z∈U):liftW (J z)∈U:=by
    rw [←E_action]
    exact U.sub_mem (U.sub_mem (hm E hE (liftW z) hz) (U.smul_mem _ hz)) (hA z hz)
  have hSeed (i:Fin 12):liftW (seed i)∈U:=by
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
  have hBasis (i:Fin 12):liftW (eu i)∈U:=by
    fin_cases i
    · change liftW (eu ((0:Fin 12)))∈U
      rw [basis_eq_0]
      simp only [map_add,map_smul]
      exact U.smul_mem ((1:ℚ)/1) (hSeed 11)
    · change liftW (eu ((1:Fin 12)))∈U
      rw [basis_eq_1]
      simp only [map_add,map_smul]
      exact U.add_mem (U.add_mem (U.smul_mem ((5:ℚ)/2) (hSeed 6)) (U.smul_mem ((-1:ℚ)/1) (hSeed 9))) (U.smul_mem ((-1:ℚ)/1) (hSeed 10))
    · change liftW (eu ((2:Fin 12)))∈U
      rw [basis_eq_2]
      simp only [map_add,map_smul]
      exact U.add_mem (U.smul_mem ((1:ℚ)/1) (hSeed 10)) (U.smul_mem ((-2:ℚ)/1) (hSeed 11))
    · change liftW (eu ((3:Fin 12)))∈U
      rw [basis_eq_3]
      simp only [map_add,map_smul]
      exact U.add_mem (U.add_mem (U.smul_mem ((1:ℚ)/1) (hSeed 6)) (U.smul_mem ((1:ℚ)/2) (hSeed 8))) (U.smul_mem ((-3:ℚ)/2) (hSeed 11))
    · change liftW (eu ((4:Fin 12)))∈U
      rw [basis_eq_4]
      simp only [map_add,map_smul]
      exact U.add_mem (U.add_mem (U.smul_mem ((-2:ℚ)/1) (hSeed 6)) (U.smul_mem ((1:ℚ)/1) (hSeed 9))) (U.smul_mem ((2:ℚ)/1) (hSeed 11))
    · change liftW (eu ((5:Fin 12)))∈U
      rw [basis_eq_5]
      simp only [map_add,map_smul]
      exact U.add_mem (U.smul_mem ((1:ℚ)/1) (hSeed 6)) (U.smul_mem ((1:ℚ)/1) (hSeed 7))
    · change liftW (eu ((6:Fin 12)))∈U
      rw [basis_eq_6]
      simp only [map_add,map_smul]
      exact U.add_mem (U.add_mem (U.add_mem (U.add_mem (U.add_mem (U.add_mem (U.smul_mem ((1:ℚ)/2) (hSeed 4)) (U.smul_mem ((9:ℚ)/2) (hSeed 6))) (U.smul_mem ((1:ℚ)/1) (hSeed 7))) (U.smul_mem ((1:ℚ)/2) (hSeed 8))) (U.smul_mem ((-1:ℚ)/1) (hSeed 9))) (U.smul_mem ((-3:ℚ)/2) (hSeed 10))) (U.smul_mem ((-1:ℚ)/2) (hSeed 11))
    · change liftW (eu ((7:Fin 12)))∈U
      rw [basis_eq_7]
      simp only [map_add,map_smul]
      exact U.add_mem (U.add_mem (U.add_mem (U.smul_mem ((1:ℚ)/1) (hSeed 5)) (U.smul_mem ((-5:ℚ)/1) (hSeed 6))) (U.smul_mem ((2:ℚ)/1) (hSeed 9))) (U.smul_mem ((2:ℚ)/1) (hSeed 10))
    · change liftW (eu ((8:Fin 12)))∈U
      rw [basis_eq_8]
      simp only [map_add,map_smul]
      exact U.add_mem (U.add_mem (U.add_mem (U.add_mem (U.add_mem (U.smul_mem ((1:ℚ)/2) (hSeed 2)) (U.smul_mem ((-1:ℚ)/2) (hSeed 6))) (U.smul_mem ((-1:ℚ)/2) (hSeed 7))) (U.smul_mem ((1:ℚ)/2) (hSeed 8))) (U.smul_mem ((1:ℚ)/2) (hSeed 9))) (U.smul_mem ((-1:ℚ)/2) (hSeed 11))
    · change liftW (eu ((9:Fin 12)))∈U
      rw [basis_eq_9]
      simp only [map_add,map_smul]
      exact U.add_mem (U.add_mem (U.add_mem (U.smul_mem ((1:ℚ)/1) (hSeed 3)) (U.smul_mem ((-1:ℚ)/1) (hSeed 8))) (U.smul_mem ((-1:ℚ)/1) (hSeed 9))) (U.smul_mem ((1:ℚ)/1) (hSeed 11))
    · change liftW (eu ((10:Fin 12)))∈U
      rw [basis_eq_10]
      simp only [map_add,map_smul]
      exact U.add_mem (U.add_mem (U.add_mem (U.add_mem (U.add_mem (U.add_mem (U.add_mem (U.add_mem (U.add_mem (U.smul_mem ((1:ℚ)/2) (hSeed 0)) (U.smul_mem ((-1:ℚ)/2) (hSeed 2))) (U.smul_mem ((-1:ℚ)/2) (hSeed 3))) (U.smul_mem ((1:ℚ)/2) (hSeed 4))) (U.smul_mem ((1:ℚ)/2) (hSeed 5))) (U.smul_mem ((5:ℚ)/2) (hSeed 6))) (U.smul_mem ((3:ℚ)/2) (hSeed 7))) (U.smul_mem ((1:ℚ)/2) (hSeed 8))) (U.smul_mem ((-1:ℚ)/2) (hSeed 10))) (U.smul_mem ((-1:ℚ)/2) (hSeed 11))
    · change liftW (eu ((11:Fin 12)))∈U
      rw [basis_eq_11]
      simp only [map_add,map_smul]
      exact U.add_mem (U.add_mem (U.add_mem (U.add_mem (U.add_mem (U.add_mem (U.add_mem (U.smul_mem ((1:ℚ)/1) (hSeed 1)) (U.smul_mem ((-1:ℚ)/1) (hSeed 4))) (U.smul_mem ((-1:ℚ)/1) (hSeed 5))) (U.smul_mem ((-4:ℚ)/1) (hSeed 6))) (U.smul_mem ((-2:ℚ)/1) (hSeed 7))) (U.smul_mem ((-1:ℚ)/1) (hSeed 8))) (U.smul_mem ((1:ℚ)/1) (hSeed 10))) (U.smul_mem ((1:ℚ)/1) (hSeed 11))
  have hW (z:W):liftW z∈U:=by
    rw [W_expand z,map_sum]
    exact U.sum_mem (fun i _=>by rw [map_smul];exact U.smul_mem _ (hBasis i))
  have hn:n0∈U:=by
    have he:n0=(1/2:ℚ) • (g-(2:ℚ) • liftW v-liftW w):=by
      apply Prod.ext
      · norm_num [n0,g,liftW]
      · apply Prod.ext
        · norm_num [n0,g,liftW]
        · funext i;fin_cases i <;> norm_num [n0,g,liftW,v,w,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    rw [he]
    exact U.smul_mem _ (U.sub_mem (U.sub_mem hg (U.smul_mem _ (hW v))) (hW w))
  have hp:p∈U:=by
    have he:p=E-n0:=by unfold E;abel
    rw [he];exact U.sub_mem hE hn
  apply top_unique
  intro x hx
  rw [V_expand x]
  exact U.add_mem (U.add_mem (U.smul_mem _ hp) (U.smul_mem _ hn)) (hW x.2.2)

#print axioms generated
end P10SharpWitness
