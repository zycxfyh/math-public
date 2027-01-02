import WildRamseyCanonicalPrefix
import WildRamseyThreshold
import WildRamseyLogDensity

namespace WildRamseyOriginalDensity
open Classical Filter Topology WildRamseyOrderedBlocks WildRamseySameColour
open WildRamseyMaximumBridge WildRamseyTwoLayer WildRamseyCanonicalPrefix
open WildRamseyThreshold
noncomputable section

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

/-- Actual ordinary and wild minima indexed by positive colour count n+1. -/
def ordinaryExists (H : SimpleGraph Y) (n : ℕ) : ∃ r,RamseyAt H (n+1) r :=
  ramsey_exists H (n+1) (by omega)
def wildExists (H : SimpleGraph Y) (n : ℕ) : ∃ r,WildRamseyAt H (n+1) r := by
  obtain ⟨r,hr⟩ := ordinaryExists H n
  exact ⟨r,ordinary_to_wild H (n+1) r hr⟩

def R (H : SimpleGraph Y) (n : ℕ) : ℕ := Nat.find (ordinaryExists H n)
def W (H : SimpleGraph Y) (n : ℕ) : ℕ := Nat.find (wildExists H n)

theorem R_least (H : SimpleGraph Y) (n : ℕ) : IsLeast {r | RamseyAt H (n+1) r} (R H n) :=
  ⟨Nat.find_spec _,fun r hr=>Nat.find_min' _ hr⟩
theorem W_least (H : SimpleGraph Y) (n : ℕ) : IsLeast {r | WildRamseyAt H (n+1) r} (W H n) :=
  ⟨Nat.find_spec _,fun r hr=>Nat.find_min' _ hr⟩

theorem W_le_R (H : SimpleGraph Y) (n : ℕ) : W H n≤R H n :=
  (W_least H n).2 (ordinary_to_wild H (n+1) (R H n) (R_least H n).1)

theorem R_ge_two (H : SimpleGraph Y) (hn : Nonbipartite H) (n : ℕ) :
    2≤R H n := by
  obtain ⟨x,y,hxy,_⟩ := hn (fun _=>false)
  obtain ⟨i,f,hf,ha⟩ := (R_least H n).1
    (fun _ _=>⟨0,by omega⟩) (fun _ _=>rfl)
  have hd := (ha x y hxy).1
  have hv : (f x).val≠(f y).val := fun h=>hd (Fin.ext h)
  have hx := (f x).isLt
  have hy := (f y).isLt
  omega

theorem doubled_original (H : SimpleGraph Y) (hn : Nonbipartite H)
    (hi : MatchingImmune H) (n : ℕ) : 2*R H n-1≤W H (n+1) :=
  original_least_doubled_bound H hn hi (n+1) (R H n) (W H (n+1))
    (by have h:=R_ge_two H hn n;omega) (R_least H n) (W_least H (n+1))

theorem adjacent_original (H : SimpleGraph Y) (hn : Nonbipartite H)
    (hi : MatchingImmune H) (n : ℕ) : R H n≤W H (n+1) := by
  have h:=doubled_original H hn hi n
  have hR:=R_ge_two H hn n
  omega

theorem R_upper (H : SimpleGraph Y) (n : ℕ) :
    R H n≤(n+2)^((n+1)*Fintype.card Y) := by
  have h := (R_least H n).2
    (ramsey_at_bound H (n+1) (by omega))
  exact h.trans (pickBound_le_pow (n+1) ((n+1)*Fintype.card Y))

def A (H : SimpleGraph Y) (n : ℕ) := Real.log (R H n : ℝ)
def B (H : SimpleGraph Y) (n : ℕ) := Real.log (W H n : ℝ)

theorem A_positive (H : SimpleGraph Y) (hn : Nonbipartite H) :
    ∀ n,0<A H n := by
  intro n
  have h:=R_ge_two H hn n
  apply Real.log_pos
  exact_mod_cast (show 1<R H n by omega)

theorem AB_sandwich (H : SimpleGraph Y) (hn : Nonbipartite H) (hi : MatchingImmune H) :
    (∀n,A H n≤B H (n+1)) ∧ (∀n,B H (n+1)≤A H (n+1)) := by
  constructor
  · intro n
    apply Real.log_le_log
    · exact_mod_cast (show 0<R H n by have h:=R_ge_two H hn n;omega)
    · exact_mod_cast adjacent_original H hn hi n
  · intro n
    apply Real.log_le_log
    · exact_mod_cast (show 0<W H (n+1) by
        have h:=adjacent_original H hn hi n
        have hh:=R_ge_two H hn n
        omega)
    · exact_mod_cast W_le_R H (n+1)

theorem A_quadratic (H : SimpleGraph Y) (hn : Nonbipartite H) :
    ∀n,A H n≤((Fintype.card Y : ℝ)+1)*((n+1 : ℕ):ℝ)^2 := by
  intro n
  have hRn := R_upper H n
  have hp : 0<(R H n:ℝ) := by
    exact_mod_cast (show 0<R H n by have h:=R_ge_two H hn n;omega)
  have hcast : (R H n:ℝ)≤((n+2 : ℕ):ℝ)^((n+1)*Fintype.card Y) := by exact_mod_cast hRn
  have hlog := Real.log_le_log hp hcast
  rw [Real.log_pow] at hlog
  have hln := Real.log_le_sub_one_of_pos (show 0<((n+2 : ℕ):ℝ) by positivity)
  push_cast at hlog hln ⊢
  have hmul := mul_le_mul_of_nonneg_left hln
    (by positivity : 0≤((n:ℝ)+1)*(Fintype.card Y:ℝ))
  have hnonneg : 0≤((n:ℝ)+1)^2 := by positivity
  unfold A
  nlinarith

/-- Exceptional colour indices in the original wild/ordinary ratio,
    including the exact finite double-log counting bound. -/
theorem original_bad_count (H : SimpleGraph Y) (hn : Nonbipartite H) (hi : MatchingImmune H)
    (ε : ℝ) (hε : 0<ε) (N : ℕ) :
    ε*((WildRamseyLogDensity.badIndices (A H) (B H) ε N).card:ℝ)≤
      Real.log (A H N)-Real.log (A H 0) :=
  WildRamseyLogDensity.bad_count_log_bound ε hε (A_positive H hn)
    (AB_sandwich H hn hi).1 (AB_sandwich H hn hi).2 N

/-- Natural density one, NOT pointwise convergence. Index j denotes the
    original positive colour count j+2. Both numbers are actual least
    thresholds over native graph colourings and native maximum matchings. -/
theorem original_density (H : SimpleGraph Y) (hn : Nonbipartite H) (hi : MatchingImmune H)
    (ε : ℝ) (hε : 0<ε) :
    Tendsto (fun N : ℕ=>
      (((Finset.range N).filter (fun j=>ε≤
        1-Real.log (W H (j+1):ℝ)/Real.log (R H (j+1):ℝ))).card:ℝ)/(N:ℝ))
      atTop (𝓝 0) := by
  have h := WildRamseyLogDensity.density_of_quadratic ε hε
      (by positivity : 0<(Fintype.card Y:ℝ)+1) (A_positive H hn)
      (AB_sandwich H hn hi).1 (AB_sandwich H hn hi).2 (A_quadratic H hn)
  convert h using 1
  funext N
  congr 1

#print axioms R_least
#print axioms W_least
#print axioms W_le_R
#print axioms R_ge_two
#print axioms doubled_original
#print axioms adjacent_original
#print axioms R_upper
#print axioms AB_sandwich
#print axioms A_quadratic
#print axioms original_bad_count
#print axioms original_density
end
end WildRamseyOriginalDensity
