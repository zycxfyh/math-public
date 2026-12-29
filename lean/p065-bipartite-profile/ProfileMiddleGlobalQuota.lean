import ProfileMiddleGlobalRound
import ProfileMiddlePowerNative
import ProfileRealPowerExtremizers

namespace SparsePartition.RealPower
noncomputable section
open scoped BigOperators
open SimpleGraph

def interScale (m : ℕ) (p : ℝ) : ℝ := (((m:ℝ)^2)/4)^p

lemma interScale_pos {m : ℕ} (hm : 0<m) (p : ℝ) : 0 < interScale m p :=
  Real.rpow_pos_of_pos (by positivity) _

lemma interF_scale {m x : ℕ} {p : ℝ} (hm : 0<m) (hx : x ≤ m) :
    F m p x=interScale m p*interF p ((x:ℝ)/m) := by
  have hmR : 0<(m:ℝ) := by exact_mod_cast hm
  have hxR : (x:ℝ) ≤ m := by exact_mod_cast hx
  have hfrac : (x:ℝ)/m ≤ 1 := (div_le_iff₀ hmR).mpr (by simpa using hxR)
  have he : g (m:ℝ) x=((m:ℝ)^2/4)*interBase ((x:ℝ)/m) := by
    unfold interBase g
    field_simp [hmR.ne'] <;> ring
  unfold F interScale interF
  rw [he,Real.mul_rpow (by positivity) (interBase_bounds (by positivity) hfrac).1]

lemma inter_low_pair_row {m b : ℕ} {p c : ℝ} (hm : 0<m) (hb : b<m) :
    (∃ x y : ℕ, 2*x ≤ m ∧ 2*y ≤ m ∧ x+y=b ∧ c=F m p x+F m p y) ↔
    lowCandidate p 3 m (m+b) c := by
  have hd : (m+b)/m=1 := div_exact hm hb (by omega)
  constructor
  · rintro ⟨x,y,hx,hy,hxy,rfl⟩
    right
    refine ⟨x,y,0,?_,?_⟩
    · unfold rowOK
      rw [hd]
      change (1:ℕ)<3 ∧ 2*x≤m ∧ 2*y≤m ∧ (0<0→2*(y+1)≤m) ∧
        ((1:ℕ)=0→y=0∧(0:ℕ)=0) ∧ ((0:ℕ)<1→(0:ℕ)<1) ∧
        m+b=1*m+x+1*y+0 ∧ x+1*y+0<m
      omega
    · unfold rowCost
      rw [hd]
      norm_num
  · intro H
    rcases H with ⟨ha,_⟩|⟨x,y,e,hrow,hcost⟩
    · omega
    · unfold rowOK at hrow
      rw [hd] at hrow
      change (1:ℕ)<3 ∧ 2*x≤m ∧ 2*y≤m ∧ (e>0→2*(y+1)≤m) ∧
        ((1:ℕ)=0→y=0∧e=0) ∧ ((0:ℕ)<1→e<1) ∧
        m+b=1*m+x+1*y+e ∧ x+1*y+e<m at hrow
      obtain ⟨_,hx,hy,_,_,he,ha,_⟩ := hrow
      have he0 : e=0 := by have := he (by omega); omega
      subst e
      unfold rowCost at hcost
      rw [hd] at hcost
      norm_num at hcost
      exact ⟨x,y,hx,hy,by omega,hcost⟩

lemma inter_trim_pair {m b x y : ℕ} {p : ℝ} (hp : 1 ≤ p)
    (hx : 2*x ≤ m) (hy : 2*y ≤ m) (hb : b<x+y) :
    ∃ u v : ℕ, 2*u ≤ m ∧ 2*v ≤ m ∧ u+v=b ∧ F m p u+F m p v<F m p x+F m p y := by
  let u := min x b
  let v := b-u
  have hu : u ≤ x := min_le_left _ _
  have hub : u ≤ b := min_le_right _ _
  have hv : v ≤ y := by
    by_cases H : x≤b
    · dsimp [u,v]; rw [min_eq_left H]; omega
    · dsimp [u,v]; rw [min_eq_right (by omega : b≤x)]; simp
  have hsum : u+v=b := by dsimp [v]; omega
  have hle (a b : ℕ) (hh : a≤b) (hb : 2*b≤m) : F m p a ≤ F m p b := by
    rcases eq_or_lt_of_le hh with rfl|h
    · exact le_rfl
    · exact (low_strict hp (by positivity) (by exact_mod_cast h) (by exact_mod_cast hb)).le
  have H : u<x∨v<y := by omega
  refine ⟨u,v,by omega,by omega,hsum,?_⟩
  rcases H with h|h
  · exact add_lt_add_of_lt_of_le
      (low_strict hp (by positivity) (by exact_mod_cast h) (by exact_mod_cast hx))
      (hle v y hv hy)
  · exact add_lt_add_of_le_of_lt (hle u x hu hx)
      (low_strict hp (by positivity) (by exact_mod_cast h) (by exact_mod_cast hy))

/-- Both complementary central orientations are considered. For odd
m a sum-h+1 complement row cannot be minimal: trim to h. -/
theorem inter_central_pair_minimum {m : ℕ} {p : ℝ} (hm : 2 ≤ m) (hp : 1 ≤ p) :
    ∃ c x y, minimumValue p 3 m (m+m/2)=some c ∧
      2*x ≤ m ∧ 2*y ≤ m ∧ x+y=m/2 ∧ c=F m p x+F m p y := by
  have hm0 : 0<m := by omega
  have ha : m+m/2 ≤ 3*m := by omega
  obtain ⟨c,hcand,hmin,_,_⟩ := exact_minimum hm0 hp ha
  have hc : minimumValue p 3 m (m+m/2)=some c := by
    unfold minimumValue
    rw [if_pos ha]
    exact List.min?_eq_some_iff.mpr ⟨values_iff.mpr hcand,
      fun d hd=>hmin d (values_iff.mp hd)⟩
  rcases hcand with H|H
  · obtain ⟨x,y,hx,hy,hsum,hcxy⟩ := (inter_low_pair_row (m:=m) (b:=m/2) hm0 (by omega)).mpr H
    exact ⟨c,x,y,hc,hx,hy,hsum,hcxy⟩
  · rw [show 3*m-(m+m/2)=m+(m-m/2) by omega] at H
    obtain ⟨x,y,hx,hy,hsum,hcxy⟩ :=
      (inter_low_pair_row (m:=m) (b:=m-m/2) hm0 (by omega)).mpr H
    by_cases he : m/2=m-m/2
    · exact ⟨c,x,y,hc,hx,hy,hsum.trans he.symm,hcxy⟩
    · obtain ⟨u,v,hu,hv,hs,hlt⟩ := inter_trim_pair hp hx hy (b:=m/2) (by omega)
      have H' : candidate p 3 m (m+m/2) (F m p u+F m p v) :=
        Or.inl ((inter_low_pair_row (m:=m) (b:=m/2) hm0 (by omega)).mp
          ⟨u,v,hu,hv,hs,rfl⟩)
      have HH := hmin _ H'
      rw [hcxy] at HH
      exfalso
      exact (not_lt_of_ge HH) hlt

/-- Reduce either parity to the normalized real half-pair. The
odd half-unit augmentation costs at most 6/m. -/
lemma inter_pair_gap {m x y : ℕ} {p : ℝ} (hm : 2 ≤ m) (hp : 2 ≤ p)
    (hp3 : p ≤ 3) (hx : 2*x ≤ m) (hy : 2*y ≤ m) (hs : x+y=m/2) :
    ∃ r : ℝ, 1/2 ≤ r ∧ r ≤ 1 ∧
      interCut p r+1/600 < interF p ((x:ℝ)/m)+interF p ((y:ℝ)/m)+6*((m%2:ℕ):ℝ)/m := by
  have hmR : 0<(m:ℝ) := by exact_mod_cast (show 0<m by omega)
  let X : ℝ := (x:ℝ)/m
  let Y : ℝ := (y:ℝ)/m
  let E : ℝ := ((m%2:ℕ):ℝ)/(2*m)
  have hX : 0 ≤ X := by dsimp [X]; positivity
  have hY : 0 ≤ Y := by dsimp [Y]; positivity
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hsumR : (x:ℝ)+(y:ℝ)=((m/2:ℕ):ℝ) := by exact_mod_cast hs
  have hdivR : 2*((m/2:ℕ):ℝ)+((m%2:ℕ):ℝ)=m := by
    exact_mod_cast (show 2*(m/2)+m%2=m by omega)
  have hsum : X+Y+E=1/2 := by
    dsimp [X,Y,E]
    field_simp [hmR.ne']
    nlinarith only [hsumR,hdivR]
  let z := min X (Y+E)
  have hz : 0 ≤ z := le_min hX (by positivity)
  have hz1 : z ≤ 1/4 := by
    by_cases H : X ≤ Y+E
    · dsimp [z]; rw [min_eq_left H]; linarith
    · dsimp [z]; rw [min_eq_right (by linarith : Y+E≤X)]; linarith
  have he : interPair p z=interF p X+interF p (Y+E) := by
    by_cases H : X ≤ Y+E
    · dsimp [z,interPair]; rw [min_eq_left H,show 1/2-X=Y+E by linarith]
    · dsimp [z,interPair]
      rw [min_eq_right (by linarith : Y+E≤X),show 1/2-(Y+E)=X by linarith,add_comm]
  obtain ⟨r,hr,hr1,H⟩ := inter_uniform_gap hp hp3 hz hz1
  have hinc := interF_lipschitz_upper hp hp3 hY (show Y≤Y+E by linarith) (show Y+E ≤ 1/2 by linarith)
  rw [he] at H
  refine ⟨r,hr,hr1,?_⟩
  change interCut p r+1/600 < interF p X+interF p Y+6*((m%2:ℕ):ℝ)/m
  have hE' : 12*((Y+E)-Y)=6*((m%2:ℕ):ℝ)/m := by dsimp [E]; ring
  linarith only [H,hinc,hE']

#print axioms interF_scale
#print axioms inter_trim_pair
#print axioms inter_central_pair_minimum
#print axioms inter_pair_gap
end
end SparsePartition.RealPower
