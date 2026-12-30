import P037OrbitRegular
namespace P037Orbit
variable {K : Type*} [Field K]

theorem sigma_ne_zero (s : K) (hs : s≠0) (n : ℕ) : sigmaSeq s n≠0 := by
  induction n with
  | zero => exact hs
  | succ n ih => exact inv_ne_zero (pow_ne_zero _ ih)

theorem sigma_pow_eq_one_iff (s : K) (n m : ℕ) :
    (sigmaSeq s n)^m=1 ↔ s^(2^n*m)=1 := by
  induction n generalizing m with
  | zero => simp [sigmaSeq]
  | succ n ih =>
    have inv_one (a : K) : a⁻¹=1 ↔ a=1 := by
      constructor
      · intro h; simpa using congrArg Inv.inv h
      · intro h; simp [h]
    rw [sigmaSeq,inv_pow,inv_one,← pow_mul,ih]
    rw [show 2^n*(2*m)=2^(n+1)*m by rw [pow_succ]; ring]

theorem two_next_zero_of_y_zero (x : FState K)
    (ha : x.x13=0) (hb : x.x14=0) (hc : x.x15=0) :
    orbit x 2=zeroState := by
  ext <;> simp [orbit,originalF,zeroState,ha,hb,hc]

theorem exceptional_neg_one (x : FState K) (r k l : K)
    (hx : observe x=scale k l (initial r (-1))) :
    orbit x 3=zeroState := by
  have ho : observe (orbit x 1)= scale l (k^2*l) (⟨0,0,0,1,r,r,1⟩ : Obs K) := by
    simp only [orbit,observe_originalF,hx,step_scale,step_neg_one]
  have h1 := congrArg Obs.a ho
  have h2 := congrArg Obs.b ho
  have h3 := congrArg Obs.c ho
  simp [observe,scale] at h1 h2 h3
  rw [show (3:ℕ)=1+2 by decide,orbit_add]
  exact two_next_zero_of_y_zero (orbit x 1) h1 h2 h3

theorem exceptional_one (x : FState K) (r k l : K)
    (hx : observe x=scale k l (initial r 1)) :
    orbit x 5=zeroState := by
  have ho : observe (orbit x 4)=zeroObs := by
    rw [observe_orbit_four,hx,four_scale]
    unfold four
    rw [step_one_four]
    ext <;> simp [scale,zeroObs]
  rw [show (5:ℕ)=4+1 by decide,orbit_add]
  exact next_zero_of_obs_zero _ ho

/-- Exact termination iff the initial projective parameter has 2-power order.
    This existence-only criterion also holds in characteristic two; the sharper
    first-zero times in the paper require odd characteristic. -/
theorem original_projective_terminates_iff (x : FState K) (r s k l : K)
    (hr : r≠0) (hs : s≠0) (hk : k≠0) (hl : l≠0)
    (hx : observe x=scale k l (initial r s)) :
    (∃ n, orbit x n=zeroState) ↔ ∃ d : ℕ, s^(2^d)=1 := by
  classical
  constructor
  · rintro ⟨n,hn⟩
    by_contra! h
    have hreg : ∀ i, sigmaSeq s i≠0 ∧ sigmaSeq s i≠1 ∧ sigmaSeq s i≠-1 := by
      intro i
      refine ⟨sigma_ne_zero s hs i,?_ ,?_⟩
      · intro he
        apply h i
        simpa using (sigma_pow_eq_one_iff s i 1).mp (by simp [he])
      · intro he
        apply h (i+1)
        simpa [pow_succ] using (sigma_pow_eq_one_iff s i 2).mp (by simp [he])
    exact regular_never_zero x r s k l hr hk hl hx hreg n hn
  · rintro ⟨d,hd⟩
    have hex : ∃ i, sigmaSeq s i=1 ∨ sigmaSeq s i=-1 := by
      refine ⟨d,Or.inl ?_⟩
      have h := (sigma_pow_eq_one_iff s d 1).mpr (by simpa using hd)
      simpa using h
    let j := Nat.find hex
    have hj : sigmaSeq s j=1 ∨ sigmaSeq s j=-1 := Nat.find_spec hex
    have hreg : ∀ i<j, sigmaSeq s i≠0 ∧ sigmaSeq s i≠1 ∧ sigmaSeq s i≠-1 := by
      intro i hi
      refine ⟨sigma_ne_zero s hs i,?_,?_⟩
      · intro he
        have hle : j ≤ i := Nat.find_min' hex (Or.inl he)
        omega
      · intro he
        have hle : j ≤ i := Nat.find_min' hex (Or.inr he)
        omega
    obtain ⟨r',k',l',_,_,_,he⟩ := regular_blocks x r s k l hr hk hl hx j hreg
    rcases hj with hj|hj
    · refine ⟨4*j+5,?_⟩
      rw [orbit_add]
      exact exceptional_one _ r' k' l' (by simpa only [hj] using he)
    · refine ⟨4*j+3,?_⟩
      rw [orbit_add]
      exact exceptional_neg_one _ r' k' l' (by simpa only [hj] using he)
#print axioms original_projective_terminates_iff
end P037Orbit
