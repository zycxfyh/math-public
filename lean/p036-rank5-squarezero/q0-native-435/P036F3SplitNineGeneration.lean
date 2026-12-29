import P036F3SplitNineTable
/- UNCOMPILED new explicit monogenic witness. Actual generator E and
   g=E²−E; use A action by g to recover all four basis vectors. -/
noncomputable section
namespace P036F3SplitNine
open Q0Native
open scoped BigOperators
def g:V:=n-liftW v
def seed:W:= (2:K) • v-T v-A v
theorem gen_defect:m E E-E=g:=by
  apply Prod.ext
  · norm_num [m,product,E,p,n,g,liftW]
  · apply Prod.ext
    · norm_num [m,product,E,p,n,g,liftW]
    · funext i;fin_cases i <;> decide
theorem gen_seed:m E g-g=liftW seed:=by
  apply Prod.ext
  · norm_num [m,product,E,p,n,g,liftW,seed]
  · apply Prod.ext
    · norm_num [m,product,E,p,n,g,liftW,seed]
    · funext i;fin_cases i <;> decide
theorem g_action (z:W):m g (liftW z)=liftW (A z):=by
  apply Prod.ext
  · norm_num [m,product,g,n,liftW]
  · apply Prod.ext
    · norm_num [m,product,g,n,liftW]
    · funext i;fin_cases i <;> simp [m,product,g,n,liftW,T,A,v,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] <;> ring
theorem basis0:eu 0= -(A (A (A seed))):=by funext i;fin_cases i <;> decide
theorem basis1:eu 1=eu 0-A (A seed):=by funext i;fin_cases i <;> decide
theorem basis2:eu 2=A seed+eu 0-eu 1:=by funext i;fin_cases i <;> decide
theorem basis3:eu 3=seed+eu 0-eu 1+eu 2:=by funext i;fin_cases i <;> decide
theorem generated:OriginalGenerated m E:=by
  intro G hE hmul
  have hG:g∈G:=by rw [←gen_defect];exact G.sub_mem (hmul _ hE _ hE) hE
  have hseed:liftW seed∈G:=by rw [←gen_seed];exact G.sub_mem (hmul _ hE _ hG) hG
  have hA (z:W)(hz:liftW z∈G):liftW (A z)∈G:=by rw [←g_action];exact hmul _ hG _ hz
  have h0:liftW (eu 0)∈G:=by rw [basis0,map_neg];exact G.neg_mem (hA _ (hA _ (hA _ hseed)))
  have h1:liftW (eu 1)∈G:=by rw [basis1,map_sub];exact G.sub_mem h0 (hA _ (hA _ hseed))
  have h2:liftW (eu 2)∈G:=by
    rw [basis2,map_sub,map_add]
    exact G.sub_mem (G.add_mem (hA _ hseed) h0) h1
  have h3:liftW (eu 3)∈G:=by
    rw [basis3,map_add,map_sub,map_add]
    exact G.add_mem (G.sub_mem (G.add_mem hseed h0) h1) h2
  have hb (i:Fin 4):liftW (eu i)∈G:=by
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3
  have hw (z:W):liftW z∈G:=by
    rw [W_expand z,map_sum]
    exact G.sum_mem (fun i _=>by rw [map_smul];exact G.smul_mem _ (hb i))
  have hn:n∈G:=by
    have hh:g+liftW v=n:=by unfold g;abel
    rw [←hh]
    exact G.add_mem hG (hw _)
  have hp:p∈G:=by
    have hh:E-n=p:=by unfold E;abel
    rw [←hh]
    exact G.sub_mem hE hn
  apply top_unique
  intro x _
  rw [V_expand x]
  exact G.add_mem (G.add_mem (G.smul_mem _ hp) (G.smul_mem _ hn)) (hw _)
#print axioms generated
end P036F3SplitNine
