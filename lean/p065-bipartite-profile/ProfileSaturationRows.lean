import ProfileRealPowerNorm

namespace SparsePartition.RealPower
open scoped BigOperators

/-- Every low quota costs at least its mass times this rate. -/
def LowRate (m : ℕ) (p w : ℝ) : Prop :=
  ∀ x : ℕ, 2*x≤m → (x:ℝ)*w≤F m p x

noncomputable def unitRate (m : ℕ) (p : ℝ) : ℝ := F m p 1

lemma mod_mass (m a : ℕ) : a=(a/m)*m+a%m := by
  have h := Nat.mod_add_div a m
  rw [Nat.mul_comm m (a/m)] at h
  omega

lemma complement_mass {k m a : ℕ} (hm : m>0) (ha : a≤k*m) (hb : 0<a%m) :
    (k*m-a)/m=k-a/m-1 ∧ (k*m-a)%m=m-a%m := by
  let r := a/m
  let b := a%m
  let t := k-r-1
  have hmass : a=r*m+b := mod_mass m a
  have hb' : b<m := Nat.mod_lt a hm
  have hr : r<k := by
    change a/m<k
    apply (Nat.div_lt_iff_lt_mul hm).mpr
    by_contra! hn
    have he : a=k*m := by omega
    rw [he] at hb
    simp at hb
  have hsum : k=r+t+1 := by dsimp [t]; omega
  have hprod : k*m=r*m+t*m+m := by
    calc
      k*m=(r+t+1)*m := congrArg (fun n:ℕ=>n*m) hsum
      _=r*m+t*m+m := by ring
  have h : k*m-a=t*m+(m-b) := by omega
  have hb0 : 0<b := hb
  have hd := div_exact hm (show m-b<m by omega) h
  have hmod := Nat.mod_add_div (k*m-a) m
  rw [hd,Nat.mul_comm m t] at hmod
  exact ⟨hd,by omega⟩

lemma low_single {m k a : ℕ} {p : ℝ} (hm : m>0) (hp : 1≤p)
    (ha : a≤k*m) (hb : 2*(a%m)≤m) :
    lowCandidate p k m a (F m p (a%m:ℕ)) := by
  by_cases he : a=k*m
  · left
    refine ⟨he,?_⟩
    simp [he,zero_cost hp]
  · right
    let r := a/m
    let t := k-r-1
    let b := a%m
    have hr : r<k := (Nat.div_lt_iff_lt_mul hm).mpr (by omega)
    have hmass : a=r*m+b := mod_mass m a
    have hblt : b<m := Nat.mod_lt a hm
    refine ⟨b,0,0,?_,?_⟩
    · change r<k ∧ 2*b≤m ∧ 2*0≤m ∧ (0>0→2*(0+1)≤m) ∧
        (t=0→(0:ℕ)=0∧(0:ℕ)=0) ∧ (t>0→0<t) ∧ a=r*m+b+t*0+0 ∧ b+t*0+0<m
      simp only [Nat.mul_zero,add_zero]
      exact ⟨hr,hb,by omega,by omega,by simp,by omega,hmass,hblt⟩
    · simp [rowCost,b,zero_cost hp]

theorem candidate_single {m k a : ℕ} {p : ℝ} (hm : m>0) (hp : 1≤p)
    (ha : a≤k*m) : candidate p k m a (F m p (a%m:ℕ)) := by
  by_cases hb : 2*(a%m)≤m
  · exact Or.inl (low_single hm hp ha hb)
  · right
    have hb0 : 0<a%m := by omega
    have h := (complement_mass hm ha hb0).2
    have hlow := low_single hm hp (show k*m-a≤k*m by omega)
      (show 2*((k*m-a)%m)≤m by rw [h]; omega)
    rw [h,Nat.cast_sub (Nat.mod_lt a hm).le,symmetry] at hlow
    exact hlow

lemma low_unit_candidate {k m a : ℕ} {p : ℝ} (hm : 2≤m) (hp : 1≤p)
    (ha : a≤k*m) (hcap : a%m≤k-a/m) :
    lowCandidate p k m a (((a%m:ℕ):ℝ)*unitRate m p) := by
  let b := a%m
  by_cases hb : b=0
  · have h := low_single (by omega : m>0) hp ha (show 2*(a%m)≤m by change 2*b≤m; omega)
    change lowCandidate p k m a (F m p b) at h
    rw [hb] at h
    simp only [Nat.cast_zero,zero_cost hp] at h
    change lowCandidate p k m a ((b:ℝ)*unitRate m p)
    simpa [hb] using h
  right
  let r := a/m
  let t := k-r-1
  have hr : r<k := by dsimp [r] at *; omega
  have hbt : b-1≤t := by dsimp [b,t,r] at *; omega
  have hmass : a=r*m+b := mod_mass m a
  have hblt : b<m := Nat.mod_lt a (by omega)
  have hbr : (b:ℝ)=1+↑(b-1:ℕ) := by exact_mod_cast (show b=1+(b-1) by omega)
  by_cases hlt : b-1<t
  · refine ⟨1,0,b-1,?_,?_⟩
    · change r<k ∧ 2*1≤m ∧ 2*0≤m ∧ (b-1>0→2*(0+1)≤m) ∧
        (t=0→(0:ℕ)=0∧b-1=0) ∧ (t>0→b-1<t) ∧
        a=r*m+1+t*0+(b-1) ∧ 1+t*0+(b-1)<m
      exact ⟨hr,by omega,by omega,by omega,fun _=>by omega,fun _=>hlt,by omega,by omega⟩
    · change (b:ℝ)*unitRate m p=rowCost p k m a 1 0 (b-1)
      simp only [rowCost,Nat.cast_zero,Nat.cast_one,zero_add,zero_cost hp,mul_zero,add_zero]
      rw [hbr]
      simp [unitRate,add_mul]
  · have ht : t=b-1 := by omega
    by_cases ht0 : t=0
    · have hb1 : b=1 := by omega
      -- direct tuple, no use of the previously introduced disjunction
      refine ⟨1,0,0,?_,?_⟩
      · change r<k ∧ 2*1≤m ∧ 2*0≤m ∧ (0>0→2*(0+1)≤m) ∧
          (t=0→(0:ℕ)=0∧(0:ℕ)=0) ∧ (t>0→0<t) ∧ a=r*m+1+t*0+0 ∧ 1+t*0+0<m
        exact ⟨hr,by omega,by omega,by omega,by simp,by omega,by omega,by omega⟩
      · change (b:ℝ)*unitRate m p=rowCost p k m a 1 0 0
        have hh : k-a/m-1=0 := ht0
        simp [rowCost,hb1,hh,unitRate]
    · refine ⟨1,1,0,?_,?_⟩
      · change r<k ∧ 2*1≤m ∧ 2*1≤m ∧ (0>0→2*(1+1)≤m) ∧
          (t=0→(1:ℕ)=0∧(0:ℕ)=0) ∧ (t>0→0<t) ∧ a=r*m+1+t*1+0 ∧ 1+t*1+0<m
        exact ⟨hr,by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩
      · change (b:ℝ)*unitRate m p=rowCost p k m a 1 1 0
        simp only [rowCost,Nat.cast_one,Nat.cast_zero,Nat.sub_zero,zero_mul,add_zero]
        change (b:ℝ)*unitRate m p=F m p 1+(t:ℝ)*F m p 1
        rw [hbr,←ht]
        simp [unitRate,add_mul]

theorem lowCandidate_rate_lower {k m a : ℕ} {p w c : ℝ} (hm : m>0)
    (hRate : LowRate m p w) (h : lowCandidate p k m a c) :
    ((a%m:ℕ):ℝ)*w≤c := by
  rcases h with ⟨ha,hc⟩|⟨z,d,e,h,hc⟩
  · simp [ha,hc]
  let r := a/m
  let t := k-r-1
  change r<k ∧ 2*z≤m ∧ 2*d≤m ∧ (e>0→2*(d+1)≤m) ∧
    (t=0→d=0∧e=0) ∧ (t>0→e<t) ∧ a=r*m+z+t*d+e ∧ z+t*d+e<m at h
  obtain ⟨_,hz,hd,he,hzero,hpos,ha,_⟩ := h
  have het : e≤t := by
    by_cases ht : t=0
    · simp [ht,(hzero ht).2]
    · exact (hpos (by omega)).le
  have hrem : a%m=z+t*d+e := by have hh : a=r*m+a%m := mod_mass m a; omega
  have hmass : ((a%m:ℕ):ℝ)=(z:ℝ)+((t-e:ℕ):ℝ)*(d:ℝ)+(e:ℝ)*(↑d+1) := by
    rw [hrem,Nat.cast_add,Nat.cast_add,Nat.cast_mul,Nat.cast_sub het]
    ring
  have h1 := hRate z hz
  have h2 := mul_le_mul_of_nonneg_left (hRate d hd) (show 0≤((t-e:ℕ):ℝ) by positivity)
  have h3 : (e:ℝ)*((↑d+1)*w)≤(e:ℝ)*F m p (↑d+1) := by
    by_cases hz : e=0
    · simp [hz]
    · have hh := hRate (d+1) (he (by omega))
      push_cast at hh
      exact mul_le_mul_of_nonneg_left hh (by positivity)
  rw [hc,hmass]
  change ((z:ℝ)+((t-e:ℕ):ℝ)*d+(e:ℝ)*(↑d+1))*w≤
    F m p z+((t-e:ℕ):ℝ)*F m p d+(e:ℝ)*F m p (↑d+1)
  nlinarith only [h1,h2,h3]

/-- At shore mass b<m, the complement has exactly one non-full coordinate. -/
lemma complement_candidate_exact {k m b : ℕ} {p c : ℝ} (hk : 1≤k) (hm : m>0)
    (hb : 0<b) (hbm : b<m) (h : lowCandidate p k m (k*m-b) c) :
    c=F m p b := by
  have hkm : m≤k*m := by simpa using Nat.mul_le_mul_right m hk
  have hdiv := complement_mass hm (by omega : b≤k*m) (by rwa [Nat.mod_eq_of_lt hbm])
  have hd : (k*m-b)/m=k-1 := by simpa [Nat.div_eq_of_lt hbm] using hdiv.1
  rcases h with ⟨ha,_⟩|⟨z,d,e,h,hc⟩
  · omega
  let r := (k*m-b)/m
  let t := k-r-1
  have ht : t=0 := by dsimp [t,r]; rw [hd]; omega
  change r<k ∧ 2*z≤m ∧ 2*d≤m ∧ (e>0→2*(d+1)≤m) ∧
    (t=0→d=0∧e=0) ∧ (t>0→e<t) ∧ k*m-b=r*m+z+t*d+e ∧ z+t*d+e<m at h
  obtain ⟨_,_,_,_,hz,_,ha,_⟩ := h
  obtain ⟨rfl,rfl⟩ := hz ht
  have hmod : (k*m-b)%m=m-b := by simpa [Nat.mod_eq_of_lt hbm] using hdiv.2
  have hh := mod_mass m (k*m-b)
  change k*m-b=r*m+(k*m-b)%m at hh
  have he : z=m-b := by simp [ht,hmod] at ha hh; omega
  rw [hc]
  have htt : k-(k*m-b)/m-1=0 := ht
  simp [rowCost,htt,he,Nat.cast_sub hbm.le,symmetry]

theorem small_shore_lower {k m b : ℕ} {p w c : ℝ} (hk : 1≤k) (hm : m>0)
    (hb : 0<b) (hbm : b<m) (hRate : LowRate m p w)
    (hc : candidate p k m b c) : min ((b:ℝ)*w) (F m p b)≤c := by
  rcases hc with hc|hc
  · have h := lowCandidate_rate_lower hm hRate hc
    rw [Nat.mod_eq_of_lt hbm] at h
    exact (min_le_left _ _).trans h
  · rw [complement_candidate_exact hk hm hb hbm hc]
    exact min_le_right _ _

#print axioms candidate_single
#print axioms low_unit_candidate
#print axioms small_shore_lower
end SparsePartition.RealPower
