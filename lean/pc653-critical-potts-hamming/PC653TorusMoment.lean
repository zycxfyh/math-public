/- PC-653 original critical q=4, rate-one single-site dynamics.
Concrete witness works for every n >= 3; only the one-step Hamming cost is claimed. -/
import PC653Moment
import Mathlib.Tactic.Tauto
import Mathlib.Algebra.Order.BigOperators.Group.Finset

noncomputable section
namespace PC653
set_option autoImplicit false
open scoped BigOperators

abbrev Site (n : ℕ) := Fin n × Fin n

def zeroAt (n : ℕ) (hn : 3 ≤ n) : Fin n := ⟨0,by omega⟩
def oneAt (n : ℕ) (hn : 3 ≤ n) : Fin n := ⟨1,by omega⟩
def lastAt (n : ℕ) (hn : 3 ≤ n) : Fin n := ⟨n-1,by omega⟩

def nextAt {n : ℕ} (hn : 3 ≤ n) (i : Fin n) : Fin n :=
  if h : i.val+1<n then ⟨i.val+1,h⟩ else zeroAt n hn
def prevAt {n : ℕ} (hn : 3 ≤ n) (i : Fin n) : Fin n :=
  if 0<i.val then ⟨i.val-1,by omega⟩ else lastAt n hn

theorem next_zero_iff {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    nextAt hn i = zeroAt n hn ↔ i = lastAt n hn := by
  unfold nextAt zeroAt lastAt
  split <;> simp [Fin.ext_iff] <;> omega
theorem prev_zero_iff {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    prevAt hn i = zeroAt n hn ↔ i = oneAt n hn := by
  have hi : i.val<n := i.isLt
  have hz : n-1≠0 := by omega
  by_cases h : 0<i.val
  · simp [prevAt,h,zeroAt,oneAt,Fin.ext_iff]
    omega
  · have hi0 : i.val=0 := by omega
    simp [prevAt,h,zeroAt,lastAt,oneAt,Fin.ext_iff,hi0,hz]

def origin (n : ℕ) (hn : 3 ≤ n) : Site n := (zeroAt n hn,zeroAt n hn)
def east (n : ℕ) (hn : 3 ≤ n) : Site n := (oneAt n hn,zeroAt n hn)
def west (n : ℕ) (hn : 3 ≤ n) : Site n := (lastAt n hn,zeroAt n hn)
def north (n : ℕ) (hn : 3 ≤ n) : Site n := (zeroAt n hn,oneAt n hn)
def south (n : ℕ) (hn : 3 ≤ n) : Site n := (zeroAt n hn,lastAt n hn)

def near (n : ℕ) (hn : 3 ≤ n) : Finset (Site n) :=
  {east n hn,west n hn,north n hn,south n hn}

def neighbors {n : ℕ} (hn : 3 ≤ n) (s : Site n) : List (Site n) :=
  [(nextAt hn s.1,s.2),(prevAt hn s.1,s.2),
   (s.1,nextAt hn s.2),(s.1,prevAt hn s.2)]

theorem near_card (n : ℕ) (hn : 3 ≤ n) : (near n hn).card = 4 := by
  have hEW : east n hn ≠ west n hn := by
    intro e
    have h := congrArg (fun s : Site n => s.1.val) e
    simp [east,west,oneAt,lastAt] at h
    omega
  have hEN : east n hn ≠ north n hn := by
    intro e
    have h := congrArg (fun s : Site n => s.1.val) e
    simp [east,north,oneAt,zeroAt] at h
  have hES : east n hn ≠ south n hn := by
    intro e
    have h := congrArg (fun s : Site n => s.1.val) e
    simp [east,south,oneAt,zeroAt] at h
  have hWN : west n hn ≠ north n hn := by
    intro e
    have h := congrArg (fun s : Site n => s.1.val) e
    simp [west,north,lastAt,zeroAt] at h
    omega
  have hWS : west n hn ≠ south n hn := by
    intro e
    have h := congrArg (fun s : Site n => s.1.val) e
    simp [west,south,lastAt,zeroAt] at h
    omega
  have hNS : north n hn ≠ south n hn := by
    intro e
    have h := congrArg (fun s : Site n => s.2.val) e
    simp [north,south,oneAt,lastAt] at h
    omega
  have hE : east n hn ∉ ({west n hn,north n hn,south n hn}:Finset (Site n)) := by
    simp [hEW,hEN,hES]
  have hW : west n hn ∉ ({north n hn,south n hn}:Finset (Site n)) := by
    simp [hWN,hWS]
  have hN : north n hn ∉ ({south n hn}:Finset (Site n)) := by simp [hNS]
  rw [near,Finset.card_insert_of_notMem hE,Finset.card_insert_of_notMem hW,
    Finset.card_insert_of_notMem hN,Finset.card_singleton]

theorem origin_mem_iff {n : ℕ} (hn : 3 ≤ n) (s : Site n) :
    origin n hn ∈ neighbors hn s ↔ s ∈ near n hn := by
  rcases s with ⟨x,y⟩
  have hL : origin n hn ∈ neighbors hn (x,y) ↔
      origin n hn = (nextAt hn x,y) ∨ origin n hn = (prevAt hn x,y) ∨
      origin n hn = (x,nextAt hn y) ∨ origin n hn = (x,prevAt hn y) := by
    simp only [neighbors,List.mem_cons,List.not_mem_nil,or_false]
  have hR : (x,y) ∈ near n hn ↔
      (x,y) = east n hn ∨ (x,y) = west n hn ∨
      (x,y) = north n hn ∨ (x,y) = south n hn := by
    simp only [near,Finset.mem_insert,Finset.mem_singleton]
  rw [hL,hR]
  constructor
  · rintro (e|e|e|e)
    · have h1 : nextAt hn x = zeroAt n hn :=
        (congrArg (fun t : Site n => t.1) e).symm
      have h2 : y = zeroAt n hn := (congrArg (fun t : Site n => t.2) e).symm
      exact Or.inr (Or.inl (Prod.ext ((next_zero_iff hn x).1 h1) h2))
    · have h1 : prevAt hn x = zeroAt n hn :=
        (congrArg (fun t : Site n => t.1) e).symm
      have h2 : y = zeroAt n hn := (congrArg (fun t : Site n => t.2) e).symm
      exact Or.inl (Prod.ext ((prev_zero_iff hn x).1 h1) h2)
    · have h1 : x = zeroAt n hn := (congrArg (fun t : Site n => t.1) e).symm
      have h2 : nextAt hn y = zeroAt n hn :=
        (congrArg (fun t : Site n => t.2) e).symm
      exact Or.inr (Or.inr (Or.inr (Prod.ext h1 ((next_zero_iff hn y).1 h2))))
    · have h1 : x = zeroAt n hn := (congrArg (fun t : Site n => t.1) e).symm
      have h2 : prevAt hn y = zeroAt n hn :=
        (congrArg (fun t : Site n => t.2) e).symm
      exact Or.inr (Or.inr (Or.inl (Prod.ext h1 ((prev_zero_iff hn y).1 h2))))
  · rintro (e|e|e|e)
    · have h1 : x = oneAt n hn := congrArg (fun t : Site n => t.1) e
      have h2 : y = zeroAt n hn := congrArg (fun t : Site n => t.2) e
      exact Or.inr (Or.inl (Prod.ext ((prev_zero_iff hn x).2 h1).symm h2.symm))
    · have h1 : x = lastAt n hn := congrArg (fun t : Site n => t.1) e
      have h2 : y = zeroAt n hn := congrArg (fun t : Site n => t.2) e
      exact Or.inl (Prod.ext ((next_zero_iff hn x).2 h1).symm h2.symm)
    · have h1 : x = zeroAt n hn := congrArg (fun t : Site n => t.1) e
      have h2 : y = oneAt n hn := congrArg (fun t : Site n => t.2) e
      exact Or.inr (Or.inr (Or.inr (Prod.ext h1.symm ((prev_zero_iff hn y).2 h2).symm)))
    · have h1 : x = zeroAt n hn := congrArg (fun t : Site n => t.1) e
      have h2 : y = lastAt n hn := congrArg (fun t : Site n => t.2) e
      exact Or.inr (Or.inr (Or.inl (Prod.ext h1.symm ((next_zero_iff hn y).2 h2).symm)))


/-- All old spins are A=0 except the four diagonals around the origin, which are
B=1. In the new configuration only the origin has been changed to B. -/
def old (n : ℕ) (hn : 3 ≤ n) (s : Site n) : Color :=
  if (s.1.val=1 ∨ s.1.val=n-1) ∧ (s.2.val=1 ∨ s.2.val=n-1)
  then 1 else 0
def new (n : ℕ) (hn : 3 ≤ n) : Config (Site n) :=
  update (old n hn) (origin n hn) 1

theorem old_origin (n : ℕ) (hn : 3 ≤ n) : old n hn (origin n hn) = 0 := by
  have h : 0≠n-1 := by omega
  simp [old,origin,zeroAt,h]

theorem actual_blue_gap (n : ℕ) (hn : 3 ≤ n) :
    blueCount (new n hn) - blueCount (old n hn) = 1 := by
  unfold new
  rw [blue_update,old_origin]
  norm_num [blue] <;> ring

/-- Initial configurations really are at Hamming distance one. -/
theorem initial_hamming (n : ℕ) (hn : 3 ≤ n) :
    hamming (old n hn) (new n hn) = 1 := by
  have he : ∀ t : Site n, old n hn t ≠ new n hn t ↔ t = origin n hn := by
    intro t
    by_cases h : t = origin n hn
    · subst t
      simp [new,update,old_origin] 
    · simp [new,update,h]
  simp [hamming,he]

/-- Exact critical heat-bath weights: exp(log 3 * matched neighbor count). -/
def weight {n : ℕ} (hn : 3 ≤ n) (x : Config (Site n))
    (s : Site n) (a : Color) : ℝ :=
  (3:ℝ)^(((neighbors hn s).map x).count a)

def prob {n : ℕ} (hn : 3 ≤ n) (x : Config (Site n))
    (s : Site n) (a : Color) : ℝ :=
  weight hn x s a / ∑ b, weight hn x s b

theorem prob_sum {n : ℕ} (hn : 3 ≤ n) (x : Config (Site n)) (s : Site n) :
    (∑ a, prob hn x s a) = 1 := by
  unfold prob
  simp only [div_eq_mul_inv]
  rw [← Finset.sum_mul,← div_eq_mul_inv]
  apply div_self
  apply ne_of_gt
  apply Finset.sum_pos
  · intro a ha
    unfold weight
    exact pow_pos (by norm_num) _
  · exact Finset.univ_nonempty

/-- No need to evaluate a full spin configuration: the four literal local
neighborhoods give exactly two A, two B before, one A, three B after. -/
theorem near_prob {n : ℕ} (hn : 3 ≤ n) {s : Site n} (hs : s ∈ near n hn) :
    prob hn (old n hn) s 1 = 9/20 ∧
    prob hn (new n hn) s 1 = 27/32 := by
  have h1 : 1<n := by omega
  have h2 : 2<n := by omega
  have hL : 0<n-1 := by omega
  have hL1 : n-1+1=n := by omega
  have hL0 : ¬n-1+1<n := by omega
  have hLz : n-1≠0 := by omega
  have hzL : 0≠n-1 := by omega
  have hLone : n-1≠1 := by omega
  have honeL : 1≠n-1 := by omega
  have hL2z : n-1-1≠0 := by omega
  have hzL2 : 0≠n-1-1 := by omega
  have hs' : s = east n hn ∨ s = west n hn ∨
      s = north n hn ∨ s = south n hn := by simpa [near] using hs
  rcases hs' with e|e|e|e <;> subst s
  all_goals
    simp [prob,weight,Fin.sum_univ_four,neighbors,nextAt,prevAt,
      new,update,old,origin,east,west,north,south,zeroAt,oneAt,lastAt,
      Prod.mk.injEq,Fin.ext_iff,h1,h2,hL,hL1,hL0,hLz,hzL,hLone,honeL,hL2z,hzL2] <;> norm_num

theorem away_prob {n : ℕ} (hn : 3 ≤ n) {s : Site n} (hs : s ∉ near n hn)
    (a : Color) :
    prob hn (new n hn) s a = prob hn (old n hn) s a := by
  have he : (neighbors hn s).map (new n hn) =
      (neighbors hn s).map (old n hn) := by
    apply List.map_congr_left
    intro t ht
    have hto : t ≠ origin n hn := by
      intro e
      subst t
      exact hs ((origin_mem_iff hn s).1 ht)
    simp [new,update,hto]
  simp [prob,weight,he]

theorem total_marginal_gap (n : ℕ) (hn : 3 ≤ n) :
    (∑ s : Site n, (prob hn (new n hn) s 1 - prob hn (old n hn) s 1)) = 63/40 := by
  have he : ∀ s : Site n,
      prob hn (new n hn) s 1 - prob hn (old n hn) s 1 =
        if s ∈ near n hn then (63/160:ℝ) else 0 := by
    intro s
    by_cases hs : s ∈ near n hn
    · obtain ⟨hl,hr⟩ := near_prob hn hs
      rw [hl,hr,if_pos hs]
      norm_num
    · rw [away_prob hn hs,if_neg hs]
      exact sub_self _
  simp_rw [he]
  rw [← Finset.sum_filter]
  have hf : (Finset.univ.filter (fun s : Site n => s ∈ near n hn)) = near n hn := by
    ext s
    simp
  rw [hf]
  simp [near_card] <;> norm_num

/-- All joint output laws of the two real heat-bath transitions have at least
this expected Hamming distance, despite initial distance one. Full mixing open. -/
theorem critical_hamming_obstruction (n : ℕ) (hn : 3 ≤ n)
    (J : Config (Site n) → Config (Site n) → ℝ)
    (hJ : OutputCoupling (old n hn) (new n hn)
      (prob hn (old n hn)) (prob hn (new n hn)) J) :
    1 + (23/40:ℝ)/((n:ℝ)^2) ≤ jointMoment J hamming := by
  have hc : 0 < Fintype.card (Site n) := by
    exact Fintype.card_pos_iff.mpr ⟨origin n hn⟩
  have h := moment_obstruction _ _ _ _ J hJ
    (prob_sum hn (old n hn)) (prob_sum hn (new n hn)) hc
    (actual_blue_gap n hn) (total_marginal_gap n hn)
  simpa [Site,Fintype.card_prod,pow_two] using h

#print axioms initial_hamming
#print axioms near_card
#print axioms near_prob
#print axioms total_marginal_gap
#print axioms critical_hamming_obstruction
end PC653
