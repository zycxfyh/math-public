import ProfilePhaseLarge

open scoped BigOperators
namespace SparsePartition.RealPower
noncomputable section

/-- A balanced residual of total b across t coordinates, distinct from the
one-exception minimizer: this score is a feasible upper witness, not a
minimum assertion.  No search or new graph representation. -/
def generalBalancedScore (p : ℝ) (m t b : ℕ) : ℝ :=
  (((t-b%t:ℕ):ℝ)*F m p (b/t:ℕ)) + ((b%t:ℕ):ℝ)*F m p (b/t+1:ℕ)

theorem rounded_residual_realized {p : ℝ} {k m r t b : ℕ}
    (hp : 1≤p) (ht : 0<t) (hb : b<m) (hk : r+t=k) :
    ∃ x : Fin k→ℕ, feasible m (r*m+b) x ∧
      cost m p x=generalBalancedScore p m t b := by
  classical
  let d := b/t
  let e := b%t
  have he : e<t := Nat.mod_lt _ ht
  have hmass : e+t*d=b := Nat.mod_add_div b t
  have hd : d≤m := (Nat.div_le_self b t).trans hb.le
  have hd1 : d+1≤m := by
    have h := Nat.div_le_self b t
    dsimp [d]
    omega
  have hsplit : e*(d+1)+(t-e)*d=b := by
    rw [Nat.mul_add,Nat.mul_one,Nat.sub_mul]
    have hle := Nat.mul_le_mul_right d he.le
    omega
  let J := Fin r ⊕ Fin e ⊕ Fin (t-e)
  let w : J→ℕ := Sum.elim (fun _=>m) (Sum.elim (fun _=>d+1) (fun _=>d))
  have hcard : Fintype.card (Fin k)=Fintype.card J := by
    simp [J] <;> omega
  let v := Fintype.equivOfCardEq hcard
  refine ⟨w∘v,⟨?_,?_⟩,?_⟩
  · intro i
    change w (v i)≤m
    generalize v i = a
    rcases a with a|a
    · simp [w]
    rcases a with a|a
    · simpa [w] using hd1
    · simpa [w] using hd
  · change (∑ i,w (v i))=r*m+b
    rw [v.sum_comp w]
    simp only [J,w,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id]
    omega
  · change (∑ i,F m p (w (v i)))=_
    rw [v.sum_comp (fun i:J=>F m p (w i))]
    simp only [J,w,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,full_cost m hp,mul_zero,zero_add]
    change (e:ℝ)*F m p (d+1:ℕ)+((t-e:ℕ):ℝ)*F m p d =
      ((t-e:ℕ):ℝ)*F m p d+(e:ℝ)*F m p (d+1:ℕ)
    ring

/-- Real rounding error for an actual balanced residual.  Its coefficient
is t (not k); the other r pure quotas contribute zero. -/
theorem rounded_residual_upper {p : ℝ} {m t b : ℕ}
    (hp : 3≤p) (ht : 0<t) (hb : b<m) :
    generalBalancedScore p m t b≤partScale p m*
      ((t:ℝ)*F 1 p ((b:ℝ)/t/m)+(t:ℝ)*p/m) := by
  let d := b/t
  let e := b%t
  let μ := (b:ℝ)/t/m
  have hm : 0<m := by omega
  have hmR : 0<(m:ℝ) := by exact_mod_cast hm
  have htR : 0<(t:ℝ) := by exact_mod_cast ht
  have he : e<t := Nat.mod_lt _ ht
  have hmass : e+t*d=b := Nat.mod_add_div b t
  have hmassR : (e:ℝ)+(t:ℝ)*(d:ℝ)=b := by exact_mod_cast hmass
  have heR : (e:ℝ)<t := by exact_mod_cast he
  have hd1 : d+1≤m := by
    have h := Nat.div_le_self b t
    dsimp [d]
    omega
  have hd : d≤m := by omega
  have hdlo : (d:ℝ)≤(b:ℝ)/t := by
    apply (le_div_iff₀ htR).mpr
    linarith only [hmassR,show 0≤(e:ℝ) by positivity,
      show (d:ℝ)*t=(t:ℝ)*d by ring]
  have hdhi : (b:ℝ)/t≤(d:ℝ)+1 := by
    apply (div_le_iff₀ htR).mpr
    linarith only [hmassR,heR,show ((d:ℝ)+1)*t=(t:ℝ)*d+t by ring]
  have hL : (d:ℝ)/m≤μ := div_le_div_of_nonneg_right hdlo hmR.le
  have hU : μ≤((d:ℝ)+1)/m := div_le_div_of_nonneg_right hdhi hmR.le
  have hstep : ((d:ℝ)+1)/m=(d:ℝ)/m+1/m := by ring
  have hμ0 : 0≤μ := by dsimp [μ]; positivity
  have hdR : (d:ℝ)≤m := by exact_mod_cast hd
  have hd1R : (d:ℝ)+1≤m := by exact_mod_cast hd1
  have hx1 : (d:ℝ)/m≤1 := (div_le_iff₀ hmR).mpr (by simpa using hdR)
  have hy1 : ((d:ℝ)+1)/m≤1 := (div_le_iff₀ hmR).mpr (by simpa using hd1R)
  have hμ1 := hU.trans hy1
  have hA := phase_unit_cost_lipschitz hp (x:=(d:ℝ)/m) (y:=μ)
    (by positivity) hx1 hμ0 hμ1
  have hB := phase_unit_cost_lipschitz hp (x:=((d:ℝ)+1)/m) (y:=μ)
    (by positivity) hy1 hμ0 hμ1
  rw [abs_of_nonpos (sub_nonpos.mpr hL)] at hA
  rw [abs_of_nonneg (sub_nonneg.mpr hU)] at hB
  have hhA := mul_le_mul_of_nonneg_left (show -((d:ℝ)/m-μ)≤1/m by linarith only [hU,hstep])
    (show 0≤p by linarith)
  have hhB := mul_le_mul_of_nonneg_left (show ((d:ℝ)+1)/m-μ≤1/m by linarith only [hL,hstep])
    (show 0≤p by linarith)
  have hA' : F 1 p ((d:ℝ)/m)≤F 1 p μ+p/m := by
    simp only [div_eq_mul_inv] at hA hhA ⊢
    linarith only [hA,hhA]
  have hB' : F 1 p (((d+1:ℕ):ℝ)/m)≤F 1 p μ+p/m := by
    push_cast
    simp only [div_eq_mul_inv] at hB hhB ⊢
    linarith only [hB,hhB]
  have hA'' := mul_le_mul_of_nonneg_left hA' (show 0≤((t-e:ℕ):ℝ) by positivity)
  have hB'' := mul_le_mul_of_nonneg_left hB' (show 0≤(e:ℝ) by positivity)
  have hcnt : ((t-e:ℕ):ℝ)+(e:ℝ)=t := by rw [Nat.cast_sub he.le]; ring
  have htotal : ((t-e:ℕ):ℝ)*F 1 p ((d:ℝ)/m)+(e:ℝ)*F 1 p (((d+1:ℕ):ℝ)/m)
      ≤(t:ℝ)*F 1 p μ+(t:ℝ)*p/m := by
    calc
      _ ≤ ((t-e:ℕ):ℝ)*(F 1 p μ+p/m)+(e:ℝ)*(F 1 p μ+p/m) := add_le_add hA'' hB''
      _ = (((t-e:ℕ):ℝ)+(e:ℝ))*(F 1 p μ+p/m) := by ring
      _ = _ := by rw [hcnt]; ring
  have hS := mul_le_mul_of_nonneg_left htotal (partScale_pos (p:=p) hm).le
  change ((t-e:ℕ):ℝ)*F m p d+(e:ℝ)*F m p (d+1:ℕ)≤_
  rw [normalized_cost hm hd,normalized_cost hm hd1]
  calc
    _ = partScale p m*(((t-e:ℕ):ℝ)*F 1 p ((d:ℝ)/m)+(e:ℝ)*F 1 p (((d+1:ℕ):ℝ)/m)) := by ring
    _ ≤ _ := hS

/-- Genuine two orientations in the original feasible quota domain.
The residual b=0 is purely full/empty and can be handled separately. -/
theorem middle_two_quotas {p : ℝ} {m r t b : ℕ}
    (hp : 1≤p) (hr : 0<r) (ht : 0<t) (hb0 : 0<b) (hb : b<m) :
    ∃ x y : Fin (r+t)→ℕ,
      feasible m (r*m+b) x ∧ feasible m (r*m+b) y ∧
      cost m p x=generalBalancedScore p m t b ∧
      cost m p y=generalBalancedScore p m (r+1) (m-b) := by
  obtain ⟨x,hx,hcx⟩ := rounded_residual_realized (r:=r) hp ht hb (rfl : r+t=r+t)
  obtain ⟨w,hw,hcw⟩ := rounded_residual_realized (k:=r+t) (r:=t-1) (t:=r+1) hp
    (by omega : 0<r+1) (by omega : m-b<m) (by omega : (t-1)+(r+1)=r+t)
  have hmass : (t-1)*m+(m-b)=(r+t)*m-(r*m+b) := by
    rw [Nat.add_mul,Nat.sub_mul]
    have htm : m≤t*m := by simpa using Nat.mul_le_mul_right m ht
    omega
  rw [hmass] at hw
  have hy := complement_feasible hw
  simp only [Fintype.card_fin] at hy
  have ha : r*m+b≤(r+t)*m := by
    rw [Nat.add_mul]
    have htm : m≤t*m := by simpa using Nat.mul_le_mul_right m ht
    omega
  rw [show (r+t)*m-((r+t)*m-(r*m+b))=r*m+b by omega] at hy
  refine ⟨x,complement m w,hx,hy,hcx,?_⟩
  rw [cost_complement hw.1]
  exact hcw


/-- Complement orientation has only one residual when 0<a<m.
This consumes the actual rowOK rather than assuming that m−a is on
the increasing half of the scalar cost. In particular it is valid if
the complementary lowCandidate is empty. -/
lemma outer_complement_candidate_single {k m a : ℕ} {p c : ℝ}
    (hp : 1≤p) (hk : 0<k) (ha : a<m)
    (hc : lowCandidate p k m (k*m-a) c) : c=F m p a := by
  have hkm : m≤k*m := by simpa using Nat.mul_le_mul_right m hk
  by_cases ha0 : a=0
  · subst a
    rcases hc with ⟨_,h⟩|⟨z,d,e,h,_⟩
    · simpa only [Nat.cast_zero,zero_cost hp] using h
    · have hdiv : (k*m-0)/m=k := by
        apply div_exact (show 0<m by omega) (show 0<m by omega)
        simp
      have hr : (k*m-0)/m<k := h.1
      omega
  have hmass : k*m-a=(k-1)*m+(m-a) := by
    rw [Nat.sub_mul]
    omega
  have hdiv : (k*m-a)/m=k-1 := div_exact (by omega : 0<m) (by omega : m-a<m) hmass
  rcases hc with ⟨he,_⟩|⟨z,d,e,h,hc⟩
  · omega
  · unfold rowOK at h
    rw [hdiv] at h
    dsimp only at h
    have ht : k-(k-1)-1=0 := by omega
    rw [ht] at h
    obtain ⟨_,_,_,_,hz,_,he,_⟩ := h
    obtain ⟨hd,hee⟩ := hz rfl
    have hz' : z=m-a := by rw [hd,hee] at he; simp at he; omega
    unfold rowCost at hc
    rw [hdiv] at hc
    dsimp only at hc
    rw [ht,hd,hee,hz'] at hc
    simp only [Nat.sub_zero,Nat.cast_zero,zero_mul,add_zero] at hc
    rw [hc,Nat.cast_sub ha.le,symmetry]

def generalOuterScore (p : ℝ) (k m a : ℕ) :=
  min (generalBalancedScore p m k a) (F m p a)

/-- Exact outer minimum once the primary low rows have the balanced
lower bound. The affine-grid support will establish hrow separately,
without rewriting the existing one-exception minimization. -/
theorem outer_minimum_of_primary_rows {k m a : ℕ} {p : ℝ}
    (hp : 1≤p) (hk : 0<k) (ha : a<m)
    (hrow : ∀ z d e, rowOK k m a z d e →
      generalBalancedScore p m k a≤rowCost p k m a z d e) :
    minimumValue p k m a=some (generalOuterScore p k m a) := by
  have hm : 0<m := by omega
  have hkm : m≤k*m := by simpa using Nat.mul_le_mul_right m hk
  have haa : a≤k*m := by omega
  obtain ⟨c,hcand,hmin,_,hall⟩ := exact_minimum hm hp haa
  have hval : (values p k m a).min?=some c :=
    List.min?_eq_some_iff.mpr ⟨values_iff.mpr hcand,fun d hd=>hmin d (values_iff.mp hd)⟩
  obtain ⟨x,hx,hcx⟩ := rounded_residual_realized (r:=0) hp hk ha (by simp : 0+k=k)
  simp only [Nat.zero_mul,zero_add] at hx
  have hU := (hall x hx).trans_eq hcx
  have hU' : c≤F m p a := by
    by_cases ha0 : a=0
    · subst a
      have hz : feasible m 0 (fun _ : Fin k=>0) := by constructor <;> simp
      have h := hall _ hz
      simpa [cost,zero_cost hp] using h
    · obtain ⟨y,hy,hyc⟩ := rounded_residual_realized (k:=k) (r:=k-1) (t:=1)
        hp (by decide : 0<1) (by omega : m-a<m) (by omega : k-1+1=k)
      have hmass : (k-1)*m+(m-a)=k*m-a := by rw [Nat.sub_mul]; omega
      rw [hmass] at hy
      have hy' := complement_feasible hy
      simp only [Fintype.card_fin] at hy'
      rw [show k*m-(k*m-a)=a by omega] at hy'
      have h := hall _ hy'
      rw [cost_complement hy.1,hyc] at h
      simp only [generalBalancedScore,Nat.mod_one,Nat.div_one,Nat.sub_zero,Nat.cast_one,
        Nat.cast_zero,one_mul,zero_mul,add_zero] at h
      rw [Nat.cast_sub ha.le,symmetry] at h
      exact h
  have hL : generalOuterScore p k m a≤c := by
    rcases hcand with h|h
    · rcases h with ⟨he,_⟩|⟨z,d,e,hr,he⟩
      · omega
      · rw [he]
        exact (min_le_left _ _).trans (hrow z d e hr)
    · rw [outer_complement_candidate_single hp hk ha h]
      exact min_le_right _ _
  have heq : c=generalOuterScore p k m a := le_antisymm (le_min hU hU') hL
  simp [minimumValue,haa,hval,heq]

/-- Direct integration with the existing finite-profile minimum. -/
theorem middle_minimum_two_balanced {p : ℝ} {m r t b : ℕ}
    (hp : 3≤p) (hr : 0<r) (ht : 0<t) (hb0 : 0<b) (hb : b<m) :
    ∃ c, minimumValue p (r+t) m (r*m+b)=some c ∧
      c≤partScale p m*((t:ℝ)*F 1 p ((b:ℝ)/t/m)+(t:ℝ)*p/m) ∧
      c≤partScale p m*(((r+1:ℕ):ℝ)*F 1 p (((m-b:ℕ):ℝ)/((r+1:ℕ):ℝ)/m)+((r+1:ℕ):ℝ)*p/m) := by
  have htm : m≤t*m := by simpa using Nat.mul_le_mul_right m ht
  have ha : r*m+b≤(r+t)*m := by rw [Nat.add_mul]; omega
  obtain ⟨c,hcand,hmin,_,hall⟩ := exact_minimum (by omega : 0<m) (show 1≤p by linarith) ha
  have hval : (values p (r+t) m (r*m+b)).min?=some c :=
    List.min?_eq_some_iff.mpr ⟨values_iff.mpr hcand,fun d hd=>hmin d (values_iff.mp hd)⟩
  obtain ⟨x,y,hx,hy,hcx,hcy⟩ := middle_two_quotas (show 1≤p by linarith) hr ht hb0 hb
  refine ⟨c,by simp [minimumValue,ha,hval],?_,?_⟩
  · exact ((hall x hx).trans_eq hcx).trans (rounded_residual_upper hp ht hb)
  · exact ((hall y hy).trans_eq hcy).trans
      (rounded_residual_upper hp (by omega : 0<r+1) (by omega : m-b<m))

#print axioms outer_complement_candidate_single
#print axioms outer_minimum_of_primary_rows
#print axioms middle_minimum_two_balanced
#print axioms rounded_residual_realized
#print axioms rounded_residual_upper
#print axioms middle_two_quotas
end
end SparsePartition.RealPower
