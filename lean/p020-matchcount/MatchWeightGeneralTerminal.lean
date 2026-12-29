import MatchWeightGeneralPath
namespace MatchingCount.DenseMode
open DenseLeaf WeightedLower SelectionLift RankTwo.AnnZero.ExactCandidate

theorem initial_general {m : Nat} (k : Key m) (r : Nat) :
    potential k r []=(legalSets k r).card*2^k.val := by
  classical
  have H : ∀ B∈legalSets k r, value k r B []=2^k.val := by
    intro B hB
    have hb:B.card=k.val+1:=(Finset.mem_powersetCard.mp (Finset.mem_filter.mp hB).1).2
    obtain ⟨p,hp⟩:=family_realize B k r hb (Finset.mem_filter.mp hB).2
    have hf:feasible k r B []:=⟨p,hp,by simp [Respects]⟩
    simp [value,hf,weight,components,reps,hb]
  unfold potential
  rw [Finset.sum_congr rfl H,Finset.sum_const,nsmul_eq_mul]
  simp

theorem mode_legal {m : Nat} (k : Key m) (hk:k.val+1≤m) :
    ∃ p:Order m,Legal k (some (mode m (k.val+1))) p := by
  let r:=mode m (k.val+1)
  have hfr:2*r≤k.val+1:=mode_feasible m (k.val+1) (by omega) hk
  have hpos:0<A m (k.val+1) r:=A_pos m _ r hk hfr
  rw [← legalSets_A k r hfr] at hpos
  obtain ⟨B,hB⟩:=Finset.card_pos.mp hpos
  obtain ⟨p,hp⟩:=family_realize B k r
    (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hB).1).2 (Finset.mem_filter.mp hB).2
  exact ⟨p,hp.1⟩

def bonus (m k : Nat) : Nat := min (m/8) (k-mode m k)/12

theorem mode_weighted_bound {m : Nat} (hm:32≤m) (k:Key m) (h2:2≤k.val+1)
    (hk:k.val+1≤m) (t:Tree m)
    (hc:Correct k (some (mode m (k.val+1))) [] t) (C:Nat)
    (hb:∀ p,Legal k (some (mode m (k.val+1))) p→actualCost p t≤C) :
    A m (k.val+1) (mode m (k.val+1))*2^(k.val+bonus m (k.val+1))≤2^C := by
  let r:=mode m (k.val+1)
  let T:=min (m/8) (k.val+1-r)
  let J:=T/12
  have hfr:2*r≤k.val+1:=mode_feasible m (k.val+1) (by omega) hk
  have hposA:0<A m (k.val+1) r:=A_pos m _ r hk hfr
  have HI:potential k r []=A m (k.val+1) r*2^k.val:=by rw [initial_general,legalSets_A k r hfr]
  have hpos:0<potential k r []:=by rw [HI];exact Nat.mul_pos hposA (by positivity)
  obtain ⟨p,hp,hs,f,hf,hW⟩:=mode_adversary hm k h2 hk [] t hc hpos
  change T≤progressAt T ([]:State m)+2*f at hf
  have h0:progressAt T ([]:State m)=0:=by simp [progressAt,touched]
  rw [h0] at hf
  have hJ:J≤f/6:=by dsimp [J];omega
  have H1:potential k r []*2^(f/6)≤2^(actualCost p t):=by
    apply Nat.le_of_mul_le_mul_right _ (by positivity :0<8^f)
    calc
      _ = potential k r []*(2^(f/6)*8^f) := by ring
      _ ≤ potential k r []*9^f := Nat.mul_le_mul_left _ (gain_power f)
      _ ≤ _ := hW
  have H2:potential k r []*2^J≤2^C:=
    ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hJ)).trans H1).trans
      (Nat.pow_le_pow_right (by omega) (hb p hp))
  rw [HI] at H2
  change A m (k.val+1) r*2^(k.val+J)≤2^C
  rw [pow_add,← mul_assoc]
  exact H2

theorem mode_path_bound {m : Nat} (hm:32≤m) (k:Key m) (h2:2≤k.val+1)
    (hk:k.val+1≤m) (C:Nat) (h:PathExact k (some (mode m (k.val+1))) C) :
    A m (k.val+1) (mode m (k.val+1))*2^(k.val+bonus m (k.val+1))≤2^C := by
  obtain ⟨t,hc,hb⟩:=h.1
  exact mode_weighted_bound hm k h2 hk t hc C hb

theorem mode_worst_bound {m : Nat} (hm:32≤m) (k:Key m) (h2:2≤k.val+1)
    (hk:k.val+1≤m) (W:Nat) (hW:WorstExact k W) :
    A m (k.val+1) (mode m (k.val+1))*2^(k.val+bonus m (k.val+1))≤2^W := by
  obtain ⟨C,hC⟩:=exact_exists k (some (mode m (k.val+1))) (mode_legal k hk)
  exact (mode_path_bound hm k h2 hk C hC).trans
    (Nat.pow_le_pow_right (by omega) (hW.2 _ _ (mode_legal k hk) hC))

theorem power_count_lower {a d h C : Nat} (ha:0<a) (hd:LeastExponent a d)
    (H:a*2^h≤2^C) : d+h≤C := by
  have hle:h≤C:=by
    by_contra hn
    have h1:2^C<2^h:=Nat.pow_lt_pow_right (by decide) (by omega)
    have h2:2^h≤a*2^h:=by
      simpa using Nat.mul_le_mul_right (2^h) (show 1≤a by omega)
    exact (not_lt_of_ge (h2.trans H)) h1
  have he:C=C-h+h:=by omega
  have H1: a*2^h≤2^(C-h)*2^h:=by
    calc
      _ ≤ 2^C:=H
      _ = _:=by rw [← pow_add,← he]
  have H2:a≤2^(C-h):=Nat.le_of_mul_le_mul_right H1 (by positivity)
  have H3:=exponent_lower hd H2
  omega

theorem mode_worst_log_lower {m : Nat} (hm:32≤m) (k:Key m) (h2:2≤k.val+1)
    (hk:k.val+1≤m) (W d:Nat) (hW:WorstExact k W)
    (hd:LeastExponent (A m (k.val+1) (mode m (k.val+1))) d) :
    d+k.val+bonus m (k.val+1)≤W := by
  have hfr:=mode_feasible m (k.val+1) (by omega) hk
  have h:=power_count_lower (A_pos m _ _ hk hfr) hd (mode_worst_bound hm k h2 hk W hW)
  omega

theorem dense_bonus {m k : Nat} (hk: k≤m) (h1:0<k) (h4:m≤4*k) :
    bonus m k=m/96 := by
  have H:=mode_feasible m k h1 hk
  have H2:m/8≤k-mode m k:=by omega
  unfold bonus
  rw [min_eq_left H2]
  omega

#print axioms mode_weighted_bound
#print axioms mode_worst_bound
#print axioms mode_worst_log_lower
#print axioms dense_bonus
end MatchingCount.DenseMode

