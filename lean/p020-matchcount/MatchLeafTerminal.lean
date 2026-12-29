import MatchLeafMedian
import MatchWorstExact
namespace MatchingCount.DenseLeaf
open RankTwo.AnnZero.ExactCandidate

theorem M_dense (m : Nat) (hm : 3≤m) :
    let r:=(m+1)/4
    2^(2*m-1)<m*M r (m-2*r) := by
  let t:=(m-3)/4
  let b:=(m-3)%4+1
  have hb1:1≤b:=by dsimp [b]; omega
  have hb4:b≤4:=by dsimp [b]; omega
  have ht : m=2*(t+1)+(2*t+b) := by
    dsimp [t,b]
    omega
  have hr : (m+1)/4=t+1 := by dsimp [t,b] at *; omega
  have hs : m-2*((m+1)/4)=2*t+b := by omega
  dsimp
  rw [hr,show m-2*(t+1)=2*t+b by omega]
  have H:=M_dense_base t b hb1 hb4
  simpa only [← ht] using H

def medianKey {m : Nat} (hm : 3≤m) : Key m := ⟨m-1,by omega⟩

theorem median_cost_lower {m d C : Nat} (hm : 3≤m) (hd : m≤2^d)
    (t : Tree m) (hc : Correct (medianKey hm) (some ((m+1)/4)) [] t)
    (hb : ∀ p, Legal (medianKey hm) (some ((m+1)/4)) p → actualCost p t≤C) :
    3*m-1-d≤C := by
  let r:=(m+1)/4
  let s:=m-2*r
  have hsum : 2*r+s=m := by dsimp [r,s]; omega
  have hk : 2*r+s=(medianKey hm).val+1:=by simp [medianKey]; omega
  have H:=combinatorial_bound (medianKey hm) r s hk t hc C hb
  have hM : M r s=Nat.choose m r*Nat.choose (m-r) s*2^s := by
    unfold M
    rw [hsum,show r+s=m-r by omega]
  rw [← hM] at H
  change M r s*2^(m-1)≤2^C at H
  have hD : 2^(2*m-1)<m*M r s := M_dense m hm
  by_contra hn
  have hpow : C+d≤3*m-2 := by omega
  have h1 : 2^(3*m-2) < (m*M r s)*2^(m-1) := by
    rw [show 3*m-2=(2*m-1)+(m-1) by omega,pow_add]
    exact Nat.mul_lt_mul_of_pos_right hD (by positivity)
  have h2 : (m*M r s)*2^(m-1) ≤ 2^(C+d) := by
    rw [pow_add]
    calc
      _ = (M r s*2^(m-1))*m := by ring
      _ ≤ 2^C*2^d := Nat.mul_le_mul H hd
  have h3 : 2^(C+d)≤2^(3*m-2) := Nat.pow_le_pow_right (by omega) hpow
  exact (not_lt_of_ge (h2.trans h3)) h1

theorem median_path_exact_lower {m d C : Nat} (hm : 3≤m) (hd : LeastExponent m d)
    (h : PathExact (medianKey hm) (some ((m+1)/4)) C) :
    3*m-1-d≤C := by
  obtain ⟨t,hc,hb⟩:=h.1
  exact median_cost_lower hm hd.1 t hc hb

#print axioms M_dense
#print axioms median_cost_lower
#print axioms median_path_exact_lower
end MatchingCount.DenseLeaf

