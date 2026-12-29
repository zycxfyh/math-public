import P036F3LiteralTable

/-! UNCOMPILED genuine monogenicity of the explicit exceptional F3 model. -/
noncomputable section
namespace P036F3Literal
open Q0Native
open scoped BigOperators

def g:V:=n-liftW v
def seed:W:=v-H v
theorem gen_defect:m E E-E=g:=by
  apply Prod.ext
  · norm_num [m,product,E,p,n,g,liftW]
  · apply Prod.ext
    · norm_num [m,product,E,p,n,g,liftW]
    · funext i;fin_cases i <;> norm_num [m,product,E,p,n,g,J,A,v,liftW,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] <;> decide
theorem gen_seed:m E g-g=liftW seed:=by
  apply Prod.ext
  · norm_num [m,product,E,p,n,g,liftW,seed]
  · apply Prod.ext
    · norm_num [m,product,E,p,n,g,liftW,seed]
    · funext i;fin_cases i <;> norm_num [m,product,E,p,n,g,H,J,A,v,liftW,seed,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
theorem g_action(z:W):m g (liftW z)=liftW (A z):=by
  apply Prod.ext
  · norm_num [m,product,g,n,liftW]
  · apply Prod.ext
    · norm_num [m,product,g,n,liftW]
    · funext i;fin_cases i <;> simp [m,product,g,n,liftW,J,A,v,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] <;> ring
theorem E_action(z:W):m E (liftW z)-liftW z-liftW (A z)=liftW (J z):=by
  apply Prod.ext
  · norm_num [m,product,E,p,n,liftW]
  · apply Prod.ext
    · norm_num [m,product,E,p,n,liftW]
    · funext i;fin_cases i <;> simp [m,product,E,p,n,liftW,J,A,v,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] <;> ring

theorem seed_recovers:seed+H seed+H (H seed)+H (H (H seed))=v:=by
  funext i;fin_cases i <;> decide

theorem generated:OriginalGenerated m E:=by
  intro G hE hmul
  have hG:g∈G:=by rw [←gen_defect];exact G.sub_mem (hmul _ hE _ hE) hE
  have hseed:liftW seed∈G:=by rw [←gen_seed];exact G.sub_mem (hmul _ hE _ hG) hG
  have hA(z:W)(hz:liftW z∈G):liftW (A z)∈G:=by rw [←g_action];exact hmul _ hG _ hz
  have hJ(z:W)(hz:liftW z∈G):liftW (J z)∈G:=by rw [←E_action];exact G.sub_mem (G.sub_mem (hmul _ hE _ hz) hz) (hA z hz)
  have hH(z:W)(hz:liftW z∈G):liftW (H z)∈G:=by rw [H,map_add];exact G.add_mem (hJ z hz) (hA z hz)
  have hv:liftW v∈G:=by
    rw [←seed_recovers,map_add,map_add,map_add]
    exact G.add_mem (G.add_mem (G.add_mem hseed (hH _ hseed)) (hH _ (hH _ hseed))) (hH _ (hH _ (hH _ hseed)))
  have hb(i:Fin 6):liftW (eu i)∈G:=by
    have h0:A (A (A v))=eu 0:=A3v
    have h1:J (A v)= -eu 1:=by funext i;fin_cases i <;> decide
    have h2:A (A v)=eu 2:=by funext i;fin_cases i <;> decide
    have h3:A v= -eu 3:=by funext i;fin_cases i <;> decide
    have h4:J v=eu 4:=by funext i;fin_cases i <;> decide
    have h5:v= -eu 5:=by funext i;fin_cases i <;> decide
    fin_cases i
    · change liftW (eu 0)∈G;rw [←h0];exact hA _ (hA _ (hA _ hv))
    · have hh:=hJ _ (hA _ hv)
      rw [h1,map_neg] at hh
      exact G.neg_mem_iff.mp hh
    · change liftW (eu 2)∈G;rw [←h2];exact hA _ (hA _ hv)
    · have hh:=hA _ hv
      rw [h3,map_neg] at hh
      exact G.neg_mem_iff.mp hh
    · change liftW (eu 4)∈G;rw [←h4];exact hJ _ hv
    · rw [h5,map_neg] at hv
      exact G.neg_mem_iff.mp hv
  have hw(z:W):liftW z∈G:=by
    rw [W_expand z,map_sum]
    exact G.sum_mem (fun i _=>by rw [map_smul];exact G.smul_mem _ (hb i))
  have hn:n∈G:=by
    have hh:g+liftW v=n:=by unfold g;abel
    rw [←hh]
    exact G.add_mem hG hv
  have hp:p∈G:=by
    have hh:E-n=p:=by unfold E;abel
    rw [←hh]
    exact G.sub_mem hE hn
  apply top_unique
  intro x _
  rw [V_expand x]
  exact G.add_mem (G.add_mem (G.smul_mem _ hp) (G.smul_mem _ hn)) (hw _)

#print axioms gen_seed
#print axioms generated
end P036F3Literal
