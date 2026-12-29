import MatchWeightPath
namespace MatchingCount.WeightedLower
open DenseLeaf RankTwo.AnnZero.ExactCandidate SelectionLift

theorem initial_potential {m : Nat} (hm:32≤m) :
    let k:=medianKey (m:=m) (by omega :3≤m)
    let r:=(m+1)/4
    potential k r []=(legalSets k r).card*2^(m-1) := by
  classical
  let k:=medianKey (m:=m) (by omega :3≤m)
  let r:=(m+1)/4
  change potential k r []=(legalSets k r).card*2^(m-1)
  unfold potential
  have H : ∀ B∈legalSets k r, value k r B []=2^(m-1) := by
    intro B hB
    have hb:B.card=k.val+1:=(Finset.mem_powersetCard.mp (Finset.mem_filter.mp hB).1).2
    obtain ⟨p,hp⟩:=family_realize B k r hb (Finset.mem_filter.mp hB).2
    have hf:feasible k r B []:=⟨p,hp,by simp [Respects]⟩
    have hcard:B.card=m:=by rw [hb]; dsimp [k,medianKey]; omega
    simp [value,hf,weight,components,reps,hcard]
  rw [Finset.sum_congr rfl H,Finset.sum_const,nsmul_eq_mul]
  simp

theorem gain_power (f : Nat) : 2^(f/6)*8^f≤9^f := by
  let q:=f/6
  let e:=f%6
  have hf:f=6*q+e:=by dsimp [q,e];omega
  have hbase:2*8^6≤9^6:=by decide
  have h1:(2*8^6)^q≤(9^6)^q:=Nat.pow_le_pow_left hbase q
  have h2:8^e≤9^e:=Nat.pow_le_pow_left (by decide) e
  change 2^q*8^f≤9^f
  calc
    _ = 2^q*(8^6)^q*8^e := by rw [hf,pow_add,pow_mul]; ring
    _ = (2*8^6)^q*8^e := by rw [mul_pow]
    _ ≤ (9^6)^q*9^e := Nat.mul_le_mul h1 h2
    _ = _ := by rw [hf,pow_add,pow_mul]

theorem weighted_median_cost_additive {m d C : Nat} (hm:32≤m) (hd:m≤2^d)
    (t:Tree m)
    (hc:Correct (medianKey (m:=m) (by omega :3≤m)) (some ((m+1)/4)) [] t)
    (hb:∀ p,Legal (medianKey (m:=m) (by omega :3≤m)) (some ((m+1)/4)) p→actualCost p t≤C) :
    3*m-1+m/96≤C+d := by
  let h3:3≤m:=by omega
  let k:=medianKey h3
  let r:=(m+1)/4
  let s:=m-2*r
  have hsum:2*r+s=m:=by dsimp [r,s];omega
  have hM:M r s=Nat.choose m r*Nat.choose (m-r) s*2^s:=by unfold M;rw [hsum,show r+s=m-r by omega]
  have H0:=legalSets_card_lower k r s (by dsimp [k,medianKey];omega)
  rw [← hM] at H0
  have HI:potential k r []=(legalSets k r).card*2^(m-1):=initial_potential hm
  have HM:2^(2*m-1)<m*M r s:=M_dense m h3
  have hMpos:0<M r s:=by
    by_contra hn
    have z:M r s=0:=by omega
    simp [z] at HM
  have hP:0<potential k r []:=by
    rw [HI]
    exact Nat.mul_pos (hMpos.trans_le H0) (by positivity)
  obtain ⟨p,hp,hs,f,hf,hW⟩:=adversary_path hm [] t hc hP
  have hprog:progress ([] : State m)=0:=by simp [progress,touched]
  rw [hprog] at hf
  have hJ:m/96≤f/6:=by omega
  have hW' : potential k r []*2^(f/6)≤2^(actualCost p t) := by
    apply Nat.le_of_mul_le_mul_right _ (by positivity :0<8^f)
    calc
      _ = potential k r []*(2^(f/6)*8^f) := by ring
      _ ≤ potential k r []*9^f := Nat.mul_le_mul_left _ (gain_power f)
      _ ≤ _ := hW
  have Hpow:2^(m/96)≤2^(f/6):=Nat.pow_le_pow_right (by omega) hJ
  have Hbound:potential k r []*2^(m/96)≤2^C :=
    ((Nat.mul_le_mul_left _ Hpow).trans hW').trans (Nat.pow_le_pow_right (by omega) (hb p hp))
  have Hlow : M r s*2^(m-1)≤potential k r []:=by
    rw [HI]
    exact Nat.mul_le_mul_right _ H0
  have Hfinal : (m*M r s)*2^(m-1)*2^(m/96)≤2^(C+d) := by
    rw [pow_add]
    calc
      _ = ((M r s*2^(m-1))*2^(m/96))*m := by ring
      _ ≤ (potential k r []*2^(m/96))*m := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ Hlow)
      _ ≤ 2^C*2^d := Nat.mul_le_mul Hbound hd
  have hstrict:2^(3*m-2+m/96)<(m*M r s)*2^(m-1)*2^(m/96):=by
    rw [show 3*m-2+m/96=(2*m-1)+(m-1)+m/96 by omega,pow_add,pow_add]
    exact Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right HM (by positivity)) (by positivity)
  by_contra hn
  have hpow:C+d≤3*m-2+m/96:=by omega
  exact (not_lt_of_ge (Hfinal.trans (Nat.pow_le_pow_right (by omega) hpow))) hstrict

theorem weighted_median_path_lower {m d C : Nat} (hm:32≤m) (hd:LeastExponent m d)
    (h:PathExact (medianKey (m:=m) (by omega :3≤m)) (some ((m+1)/4)) C) :
    3*m-1+m/96≤C+d := by
  obtain ⟨t,hc,hb⟩:=h.1
  exact weighted_median_cost_additive hm hd.1 t hc hb

theorem weighted_median_worst_lower {m d W : Nat} (hm:32≤m) (hd:LeastExponent m d)
    (hW:WorstExact (medianKey (m:=m) (by omega :3≤m)) W) :
    3*m-1+m/96≤W+d := by
  have hfeas:=median_legal (m:=m) (by omega)
  obtain ⟨A,hA⟩:=exact_exists (medianKey (m:=m) (by omega :3≤m)) (some ((m+1)/4)) hfeas
  have ha:=weighted_median_path_lower hm hd hA
  have hAW:=hW.2 ((m+1)/4) A hfeas hA
  omega

theorem weighted_median_exists {m d : Nat} (hm:32≤m) (hd:LeastExponent m d) :
    ∃ C W, PathExact (medianKey (m:=m) (by omega :3≤m)) none C ∧
       WorstExact (medianKey (m:=m) (by omega :3≤m)) W ∧ 3*m-1+m/96≤W+d ∧ W≤C := by
  obtain ⟨C,W,hC,hW,hWC⟩:=worst_exact_exists (medianKey (m:=m) (by omega :3≤m))
  exact ⟨C,W,hC,hW,weighted_median_worst_lower hm hd hW,hWC⟩

#print axioms initial_potential
#print axioms gain_power
#print axioms weighted_median_cost_additive
#print axioms weighted_median_worst_lower
#print axioms weighted_median_exists
end MatchingCount.WeightedLower

