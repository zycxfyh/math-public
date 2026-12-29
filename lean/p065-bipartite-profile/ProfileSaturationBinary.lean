import ProfileSaturationPhase

namespace SparsePartition.RealPower

/-- Find an adjacent true/false bracket by bisection; second component
    counts the midpoint tests. No global order assumption is needed for
    the bracket itself. -/
def bracketSearch (f:ℕ→Bool) (lo hi:ℕ) : ℕ×ℕ :=
  if lo+1<hi then
    let mid := (lo+hi)/2
    let out := if f mid then bracketSearch f mid hi else bracketSearch f lo mid
    (out.1,out.2+1)
  else (lo,0)
termination_by hi-lo
decreasing_by all_goals omega

theorem bracketSearch_spec (f:ℕ→Bool) (lo hi:ℕ) (hlo:lo<hi)
    (hflo:f lo=true) (hfhi:f hi=false) :
    lo≤(bracketSearch f lo hi).1 ∧ (bracketSearch f lo hi).1<hi ∧
      f (bracketSearch f lo hi).1=true ∧ f ((bracketSearch f lo hi).1+1)=false := by
  rw [bracketSearch]
  split
  · rename_i h
    let mid := (lo+hi)/2
    have h1 : lo<mid := by dsimp [mid]; omega
    have h2 : mid<hi := by dsimp [mid]; omega
    by_cases hmid : f mid=true
    · have hr := bracketSearch_spec f mid hi h2 hmid hfhi
      simp only [show f ((lo+hi)/2)=true from hmid,ite_true]
      exact ⟨(le_of_lt h1).trans hr.1,hr.2⟩
    · have hmid' : f mid=false := by cases h':f mid <;> simp_all
      have hr := bracketSearch_spec f lo mid h1 hflo hmid'
      simp only [show f ((lo+hi)/2)=false from hmid',Bool.false_eq_true,ite_false]
      exact ⟨hr.1,hr.2.1.trans h2,hr.2.2⟩
  · rename_i hn
    have hh : hi=lo+1 := by omega
    exact ⟨le_rfl,hlo,hflo,by simpa [hh] using hfhi⟩
termination_by hi-lo
decreasing_by all_goals omega

/-- Native logarithmic midpoint-test bound, for any predicate. -/
theorem bracketSearch_steps (f:ℕ→Bool) (lo hi d:ℕ) (h : hi-lo≤2^d) :
    (bracketSearch f lo hi).2≤d := by
  induction d generalizing lo hi with
  | zero =>
    rw [bracketSearch]
    simp only [pow_zero] at h
    split
    · omega
    · simp
  | succ d ih =>
    rw [bracketSearch]
    split
    · rename_i hp
      let mid := (lo+hi)/2
      have hL : mid-lo≤2^d := by dsimp [mid]; rw [pow_succ] at h; omega
      have hR : hi-mid≤2^d := by dsimp [mid]; rw [pow_succ] at h; omega
      by_cases hmid : f mid=true
      · simp only [show f ((lo+hi)/2)=true from hmid,ite_true]
        exact Nat.succ_le_succ (ih mid hi hR)
      · have hmid' : f mid=false := by cases h':f mid <;> simp_all
        simp only [show f ((lo+hi)/2)=false from hmid',Bool.false_eq_true,ite_false]
        exact Nat.succ_le_succ (ih lo mid hL)
    · simp

def satPred (p m b:ℕ) : Bool := decide (b*FNat m p 1≤FNat m p b)

def saturatedFast (p m:ℕ) : ℕ :=
  let h:=m/2
  if FNat m p h≤halfUp m*FNat m p 1 then FNat m p h
  else
    let t := (bracketSearch (satPred p m) h m).1
    max (saturatedScoreNat p m t) (saturatedScoreNat p m (t+1))

-- Exact candidate correctness uses the previously verified phase and crossing.
theorem saturatedFast_correct {p m : ℕ} (hp : 1≤p) (hm : 2≤m) :
    saturatedNat p m=some (saturatedFast p m) := by
  let h := m/2
  have hpR : (1:ℝ)≤p := by exact_mod_cast hp
  have hh : h<m := by dsimp [h]; omega
  have h1 : 1≤m := by omega
  have hcast := saturatedNat_cast p m (by omega)
  by_cases hphase : FNat m p h≤halfUp m*FNat m p 1
  · have hR : F m p h≤(halfUp m:ℝ)*unitRate m p := by
      have hC : (↑(FNat m p h):ℝ)≤(↑(halfUp m*FNat m p 1):ℝ) := by exact_mod_cast hphase
      simpa [FNat_cast hh.le,Nat.cast_mul,FNat_cast h1,unitRate] using hC
    have hmax := all_k_ceiling (k:=m) hm (by omega) hpR hR
    rw [saturated_maximum (by omega : 1≤m) hm (by omega) hpR] at hmax
    rw [hmax] at hcast
    unfold saturatedFast
    rw [if_pos hphase]
    cases he : saturatedNat p m with
    | none => simp [he] at hcast
    | some n =>
      simp [he] at hcast
      have hn : (n:ℝ)=F m p h := by exact hcast.symm
      rw [←FNat_cast hh.le] at hn
      exact congrArg some (by exact_mod_cast hn)
  · have hfalse : (halfUp m:ℝ)*unitRate m p < F m p h := by
      have hC : (↑(halfUp m*FNat m p 1):ℝ)<(↑(FNat m p h):ℝ) := by
        exact_mod_cast (lt_of_not_ge hphase)
      simpa [FNat_cast hh.le,Nat.cast_mul,FNat_cast h1,unitRate] using hC
    have hhw : (h:ℝ)*unitRate m p≤(halfUp m:ℝ)*unitRate m p :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (halfUp_spec hm).1) (unit_nonneg m p hm)
    have hrate : unitRate m p≤centerRate m p := by
      unfold centerRate
      change unitRate m p≤F m p h/(h:ℝ)
      have hh0 : 0<(h:ℝ) := by exact_mod_cast (show 0<h by dsimp [h]; omega)
      apply (le_div_iff₀ hh0).mpr
      simpa [mul_comm] using (hhw.trans hfalse.le)
    have hpred (b:ℕ) (hb:b≤m) : satPred p m b=true ↔
        (b:ℝ)*unitRate m p≤F m p b := by
      unfold satPred
      rw [decide_eq_true_eq]
      constructor
      · intro hn
        have hc : (↑(b*FNat m p 1):ℝ)≤(↑(FNat m p b):ℝ) := by exact_mod_cast hn
        simpa [Nat.cast_mul,FNat_cast h1,FNat_cast hb,unitRate] using hc
      · intro hr
        have hc : (↑(b*FNat m p 1):ℝ)≤(↑(FNat m p b):ℝ) := by
          simpa [Nat.cast_mul,FNat_cast h1,FNat_cast hb,unitRate] using hr
        exact_mod_cast hc
    have hlow : satPred p m h=true := (hpred h hh.le).mpr (hhw.trans hfalse.le)
    have hhi : satPred p m m=false := by
      have hw : 0<FNat m p 1 := by unfold FNat; exact pow_pos (by omega) _
      have hmz : FNat m p m=0 := by simp [FNat,show p≠0 by omega]
      unfold satPred
      rw [hmz,decide_eq_false_iff_not]
      exact not_le_of_gt (mul_pos (by omega) hw)
    let t := (bracketSearch (satPred p m) h m).1
    have ht := bracketSearch_spec (satPred p m) h m hh hlow hhi
    change h≤t∧t<m∧satPred p m t=true∧satPred p m (t+1)=false at ht
    obtain ⟨u,hu,hum,hPu,hiff,hs⟩ := unit_phase_crossing hm hpR (unit_phase_rate hm hpR hrate)
    have htu : t≤u := (hiff t ht.1 ht.2.1).mp ((hpred t ht.2.1.le).mp ht.2.2.1)
    have hut : u≤t := by
      by_contra! h
      have hnext := (hiff (t+1) (by omega) (by omega)).mpr (by omega)
      have htrue := (hpred (t+1) (by omega)).mpr hnext
      rw [ht.2.2.2] at htrue
      contradiction
    have heu : u=t := le_antisymm hut htu
    rw [heu] at hs
    have hnext : (min (t+1) (m-1):ℕ)≤m := by omega
    have hs' : saturatedMaximum (p:ℝ) m=some ((↑(max (saturatedScoreNat p m t)
        (saturatedScoreNat p m (t+1))):ℝ)) := by
      by_cases hnext' : t+1<m
      · rw [Nat.cast_max,saturatedScoreNat_cast (by omega) ht.2.1.le,
          saturatedScoreNat_cast (by omega) hnext'.le]
        simpa [min_eq_left (show t+1≤m-1 by omega)] using hs
      · have htm : t+1=m := by omega
        have hmz : FNat m p m=0 := by simp [FNat,show p≠0 by omega]
        have hz : saturatedScoreNat p m (t+1)=0 := by simp [htm,saturatedScoreNat,hmz]
        have hmin : min (t+1) (m-1)=t := by omega
        rw [hmin,max_self] at hs
        rw [hz,max_zero,saturatedScoreNat_cast (by omega) ht.2.1.le]
        exact hs
    rw [hs'] at hcast
    unfold saturatedFast
    rw [if_neg hphase]
    change saturatedNat p m=some (max (saturatedScoreNat p m t) (saturatedScoreNat p m (t+1)))
    cases he : saturatedNat p m with
    | none => simp [he] at hcast
    | some n =>
      simp [he] at hcast
      exact congrArg some (by exact_mod_cast hcast.symm)

set_option maxRecDepth 8192
-- Well-founded recursion is executable; the kernel proof below consumes its
-- verified exact equivalence instead of using #eval as an oracle.
example : saturatedFast 2 26=12500 := Option.some.inj
  ((saturatedFast_correct (p:=2) (m:=26) (by decide) (by decide)).symm.trans (by decide))
example : saturatedFast 2 10=486 := Option.some.inj
  ((saturatedFast_correct (p:=2) (m:=10) (by decide) (by decide)).symm.trans (by decide))
example : saturatedFast 2 4=16 := Option.some.inj
  ((saturatedFast_correct (p:=2) (m:=4) (by decide) (by decide)).symm.trans (by decide))
#eval saturatedFast 2 26
#eval saturatedFast 2 10
#eval saturatedFast 2 4
#eval bracketSearch (satPred 2 26) 13 26

#print axioms bracketSearch_spec
#print axioms bracketSearch_steps
#print axioms saturatedFast_correct
end SparsePartition.RealPower
