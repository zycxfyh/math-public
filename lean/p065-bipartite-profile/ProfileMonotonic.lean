import ProfileExtremizers
import Mathlib.Algebra.BigOperators.Fin

open scoped BigOperators
namespace SparsePartition

lemma minimum_quota_realized {k m a : ℕ} {c : ℤ} (ha:a≤k*m)
    (hc : minimumValue k m a=some c) :
    ∃ x : Fin k→ℕ, feasible m a x ∧ score m x=c :=
  candidate_realized ha (min_candidate ha hc)

lemma append_pure_quota {k m a b : ℕ} {x : Fin k→ℕ} (hx:feasible m a x)
    (hb : b=0∨b=m) :
    feasible m (b+a) (Fin.cons b x) ∧ score m (Fin.cons b x)=score m x := by
  constructor
  · constructor
    · intro i
      refine Fin.cases ?_ (fun j=>?_) i
      · simpa only [Fin.cons_zero] using (show b≤m by rcases hb with rfl|rfl <;> omega)
      · simpa only [Fin.cons_succ] using hx.1 j
    · rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero,Fin.cons_succ,hx.2]
  · unfold score
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero,Fin.cons_succ]
    rcases hb with rfl|rfl <;> simp [f_zero,f_full]

theorem maximum_succ_le {k m : ℕ} {c d : ℤ} (hk:k>0) (hm:m>0)
    (hc : maximumValue k m=some c) (hd : maximumValue (k+1) m=some d) :
    d≤c := by
  have hmem : d∈maxValues (k+1) m := (List.max?_eq_some_iff.mp hd).1
  obtain ⟨a,ha,hmin⟩ := List.mem_filterMap.mp hmem
  have ha' : a≤(k+1)*m := by have := List.mem_range.mp ha; omega
  let b:=if a≤k*m then 0 else m
  have hpure : b=0∨b=m := by by_cases h:a≤k*m <;> simp [b,h]
  have hba : b≤a := by
    by_cases h:a≤k*m
    · simp [b,h]
    · have hle : m≤k*m := by simpa using Nat.mul_le_mul_right m (show 1≤k by omega)
      simp [b,h]; omega
  have hdiff : a-b≤k*m := by
    by_cases h:a≤k*m
    · simpa [b,h] using h
    · simp [b,h]; rw [Nat.add_mul,one_mul] at ha'; omega
  obtain ⟨v,hv⟩ := min_value_exists hk hm hdiff
  obtain ⟨x,hx,hxs⟩ := minimum_quota_realized hdiff hv
  obtain ⟨hy,hys⟩ := append_pure_quota hx hpure
  rw [show b+(a-b)=a by omega] at hy
  have hle := min_le_quota (by omega : k+1>0) hm ha' hmin hy
  rw [hys,hxs] at hle
  have hvmem : v∈maxValues k m := List.mem_filterMap.mpr ⟨a-b,List.mem_range.mpr (by omega),hv⟩
  exact hle.trans ((List.max?_eq_some_iff.mp hc).2 v hvmem)

theorem maximum_antitone_parts {k l m : ℕ} {c d : ℤ} (hk:k>0) (hm:m>0)
    (hkl:k≤l) (hc:maximumValue k m=some c) (hd:maximumValue l m=some d) : d≤c := by
  have haux : ∀ e : ℕ, ∀ v : ℤ, maximumValue (k+e) m=some v → v≤c := by
    intro e
    induction e with
    | zero =>
      intro v hv
      have heq : v=c := Option.some.inj ((by simpa using hv : maximumValue k m=some v).symm.trans hc)
      exact heq.le
    | succ e ih =>
      intro v hv
      have hk' : k+e>0 := by omega
      obtain ⟨w,hw,_,_⟩ := native_maximum (k:=k+e) (m:=m) hk' hm
      have hle := maximum_succ_le (k:=k+e) hk' hm hw (by simpa [Nat.add_assoc] using hv)
      exact hle.trans (ih w hw)
  have he : k+(l-k)=l := by omega
  exact haux (l-k) d (by rwa [he])

set_option maxRecDepth 16384 in
set_option maxHeartbeats 10000000 in
lemma four_small_odd_exact {u : ℕ} (hu:4≤u) (hu':u≤10) :
    maximumValue 4 (2*u+1)=some (oddTarget u) := by
  have hh : u=4∨u=5∨u=6∨u=7∨u=8∨u=9∨u=10 := by omega
  rcases hh with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem fourplus_strict_all {k m : ℕ} (hk:4≤k) (hm:m=6∨8≤m) :
    ∃ c, maximumValue k m=some c ∧ c<threeClosed m := by
  let u:=m/2
  have hmpos : m>0 := by rcases hm with h|h <;> omega
  have hmod:=Nat.mod_lt m (by decide : 2>0)
  have hdiv:=Nat.mod_add_div m 2
  by_cases he : m%2=0
  · have heq : m=2*u := by dsimp [u]; omega
    have hu : 3≤u := by rcases hm with h|h <;> omega
    rw [heq,threeClosed_even]
    exact even_fourplus_strict hk hu
  · have heq : m=2*u+1 := by dsimp [u]; omega
    have hu : 4≤u := by rcases hm with h|h <;> omega
    by_cases hs : u≤10
    · have hFour := four_small_odd_exact hu hs
      obtain ⟨c,hc,_,_⟩ := native_maximum (k:=k) (m:=m) (by omega) hmpos
      rw [←heq] at hFour
      have hle := maximum_antitone_parts (by decide : 4>0) hmpos hk hFour hc
      have hp : oddTarget u<threeClosed m := by
        rw [heq,threeClosed_odd,if_pos hs]
        unfold oddTarget
        push_cast
        omega
      exact ⟨c,hc,hle.trans_lt hp⟩
    · rw [heq,threeClosed_odd,if_neg hs]
      exact odd_fourplus_strict hk (by omega)
end SparsePartition
