/-
An arbitrarily long tie between two different clocks. Lean 4.35.0, Init only.
The recurrence counts four allowed jumps, permitting repeats. The modulus
is 3*m throughout. From a common sign sum p, use positions p-m*r and
p+m*r with r the signed count of long choices. Only a boundary at ±m can
affect the difference while the remaining horizon stays in [-m, m].
-/
import Init

namespace ClockHorizon

def walks (m a : Int) : Nat → Int → Int
  | 0, z => if z % (m*3) = 0 then 1 else 0
  | k+1, z =>
    walks m a k (z+1) + walks m a k (z-1) +
    walks m a k (z+a) + walks m a k (z-a)

private def tick (r : Int) : Int := if r % 3 = 0 then 1 else 0

-- When every remaining direction is positive, decide which steps are long.
private def bias : Nat → Int → Int
  | 0, r => tick (1-r) - tick (1+r)
  | k+1, r => bias k r + bias k (r+1)

private theorem swing (k : Nat) (r : Int) :
    bias k r + bias k (r+1) = -bias k (r-1) := by
  induction k generalizing r with
  | zero =>
    have cycle (s : Int) : tick s + tick (s+1) + tick (s-1) = 1 := by
      unfold tick
      split <;> split <;> split <;> omega
    have h := cycle (1+r)
    have g := cycle (1-r)
    simp only [bias, ← Int.add_assoc, ← Int.add_sub_assoc, show 1 - (r+1) = 1-r-1 by omega,
      show 1 - (r-1) = 1-r+1 by omega]
    omega
  | succ k ih =>
    simp only [bias, Int.sub_add_cancel]
    have h := ih (r+1)
    rw [Int.add_sub_cancel] at h
    have := ih r
    omega

private theorem period (k : Nat) (r : Int) : bias k (r+3) = bias k r := by
  induction k generalizing r with
  | zero =>
    simp only [bias, tick]
    split <;> split <;> split <;> split <;> omega
  | succ k ih =>
    rw [bias, bias, ih, show r+3+1 = r+1+3 by omega, ih]

private theorem half_turn (k : Nat) (r : Int) :
    bias (k+3) r = -bias k r := by
  have step (n : Nat) (x : Int) : bias (n+1) x = -bias n (x-1) := by
    rw [bias, swing]
  rw [step, step, step]
  have := period k (r-1-1-1)
  rw [show r-1-1-1+3 = r by omega] at this
  omega

private theorem first (t : Nat) : bias (6*t+7) 0 = 1 := by
  induction t with
  | zero =>
    rw [show 6*0+7 = 1+3+3 by decide, half_turn, half_turn]
    decide
  | succ t ih =>
    rw [show 6*(t+1)+7 = 6*t+7+3+3 by omega, half_turn, half_turn, ih]
    decide

private theorem boundary (m r : Int) (hm : 0 < m) :
    walks m (m-1) 0 (m-m*r) - walks m (m+1) 0 (m+m*r) = bias 0 r := by
  have reduce (z : Int) : (m*z) % (m*3) = 0 ↔ z % 3 = 0 := by
    rw [← Int.dvd_iff_emod_eq_zero, ← Int.dvd_iff_emod_eq_zero]
    exact Int.mul_dvd_mul_iff_left (by omega)
  rw [show m-m*r = m*(1-r) by rw [Int.mul_sub, Int.mul_one],
      show m+m*r = m*(1+r) by rw [Int.mul_add, Int.mul_one]]
  simp only [walks, bias, tick, reduce]

private theorem symmetric (m a z : Int) : walks m a 0 (-z) = walks m a 0 z := by
  simp only [walks, ← Int.dvd_iff_emod_eq_zero, Int.dvd_neg]

private theorem interior (m p r : Int) (lo : -m < p) (hi : p < m) :
    walks m (m-1) 0 (p-m*r) = walks m (m+1) 0 (p+m*r) := by
  have eq (h : m ∣ p) : p = 0 :=
    Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h (by omega)
  have h₁ : m ∣ m*3 := Int.dvd_mul_right _ _
  have h₂ : m ∣ m*r := Int.dvd_mul_right _ _
  by_cases h : p = 0
  · subst p
    simp only [Int.zero_sub, Int.zero_add, symmetric]
    rfl
  · have na : ¬ m*3 ∣ p-m*r := by
      intro he
      have d := Int.dvd_add (Int.dvd_trans h₁ he) h₂
      exact h (eq (by simpa only [Int.sub_add_cancel] using d))
    have nb : ¬ m*3 ∣ p+m*r := by
      intro he
      have d := Int.dvd_sub (Int.dvd_trans h₁ he) h₂
      exact h (eq (by simpa only [Int.add_sub_cancel] using d))
    simp only [walks, ← Int.dvd_iff_emod_eq_zero, na, nb, ite_false]

private theorem strip (m : Int) (hm : 0 < m) (k : Nat) (p r : Int)
    (lo : -m ≤ p-k) (hi : p+k ≤ m) :
    walks m (m-1) k (p-m*r) - walks m (m+1) k (p+m*r) =
      (if p+k = m then bias k r else 0) +
      (if p-k = -m then bias k (-r) else 0) := by
  induction k generalizing p r with
  | zero =>
    simp only [Int.natCast_zero, Int.add_zero, Int.sub_zero]
    by_cases hp : p = m
    · subst p
      rw [boundary m r hm, ite_eq_left rfl, ite_eq_right (by omega), Int.add_zero]
    by_cases hn : p = -m
    · subst p
      rw [ite_eq_right hp, ite_eq_left rfl, Int.zero_add]
      have ha : -m - m*r = -(m - m*(-r)) := by rw [Int.mul_neg]; omega
      have hb : -m + m*r = -(m + m*(-r)) := by rw [Int.mul_neg]; omega
      rw [ha, hb, symmetric, symmetric]
      exact boundary m (-r) hm
    rw [interior m p r (by omega) (by omega), ite_eq_right hp, ite_eq_right hn]
    omega
  | succ k ih =>
    have s₁ := ih (p+1) r (by omega) (by omega)
    have s₂ := ih (p-1) r (by omega) (by omega)
    have l₁ := ih (p+1) (r+1) (by omega) (by omega)
    have l₂ := ih (p-1) (r-1) (by omega) (by omega)
    have np : p+1-k ≠ -m := by omega
    have nn : p-1+k ≠ m := by omega
    simp only [np, nn, ite_false, Int.zero_add, Int.add_zero] at s₁ s₂ l₁ l₂
    rw [show p+1-m*r = p-m*r+1 by omega,
        show p+1+m*r = p+m*r+1 by omega] at s₁
    rw [show p-1-m*r = p-m*r-1 by omega,
        show p-1+m*r = p+m*r-1 by omega] at s₂
    rw [show p+1-m*(r+1) = p-m*r-(m-1) by rw [Int.mul_add, Int.mul_one]; omega,
        show p+1+m*(r+1) = p+m*r+(m+1) by rw [Int.mul_add, Int.mul_one]; omega] at l₁
    rw [show p-1-m*(r-1) = p-m*r+(m-1) by rw [Int.mul_sub, Int.mul_one]; omega,
        show p-1+m*(r-1) = p+m*r-(m+1) by rw [Int.mul_sub, Int.mul_one]; omega,
        show -(r-1) = -r+1 by omega] at l₂
    rw [walks, walks, bias, bias]
    rw [show p+↑(k+1) = p+1+k by omega, show p-↑(k+1) = p-1-k by omega]
    by_cases h₁ : p+1+k = m <;> by_cases h₂ : p-1-k = -m
    all_goals simp only [h₁, h₂, ite_true, ite_false] at s₁ s₂ l₁ l₂ ⊢
    all_goals omega

/-- A clock with jumps ±1, ±(m-1) ties the one with jumps ±1, ±(m+1)
at every length below m. Both clocks have 3m marks. -/
theorem tie (m k : Nat) (h : k < m) :
    walks m (m-1) k 0 = walks m (m+1) k 0 := by
  have x := strip m (by omega) k 0 0 (by omega) (by omega)
  simp only [Int.mul_zero, Int.sub_zero, Int.add_zero, Int.zero_add, Int.zero_sub] at x
  split at x <;> split at x <;> omega

/-- The first difference is exactly two when m = 7, 13, 19, ... -/
theorem difference (t : Nat) (m : Nat) (h : m = 6*t+7) :
    walks m (m-1) m 0 - walks m (m+1) m 0 = 2 := by
  have x := strip m (by omega) m 0 0 (by omega) (by omega)
  simp only [Int.mul_zero, Int.sub_zero, Int.add_zero, Int.zero_add, Int.zero_sub,
    Int.neg_zero, ite_true] at x
  rw [x, h, first]
  decide

/-- Any prescribed finite observation horizon misses two clocks which
are distinguished at a later length. -/
theorem no_uniform_bound (limit : Nat) :
    ∃ m : Nat, 7 ≤ m ∧ m % 2 = 1 ∧ limit < m ∧
      (∀ k : Nat, k ≤ limit → walks m (m-1) k 0 = walks m (m+1) k 0) ∧
      walks m (m-1) m 0 - walks m (m+1) m 0 = 2 := by
  refine ⟨6*limit+7, by omega, by omega, by omega, ?_, difference limit _ rfl⟩
  exact fun k h => tie _ k (by omega)


/- The graph itself. Integers differing by a multiple of 3m name the same
vertex. An isomorphism can move 0 and need not be a multiplier. -/

def neighbours (m a x : Int) : List Int :=
  [(x+1) % (m*3), (x-1) % (m*3), (x+a) % (m*3), (x-a) % (m*3)]

def adjacent (m a x y : Int) : Prop := y % (m*3) ∈ neighbours m a x

structure Relabel (m a b : Int) (f : Int → Int) : Prop where
  same : ∀ x y, f x % (m*3) = f y % (m*3) ↔ x % (m*3) = y % (m*3)
  onto : ∀ y, ∃ x, f x % (m*3) = y % (m*3)
  edges : ∀ x y, adjacent m a x y ↔ adjacent m b (f x) (f y)

private theorem canonical (m a x y : Int) (h : y ∈ neighbours m a x) :
    y % (m*3) = y := by
  simp only [neighbours, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl|rfl|rfl|rfl <;> exact Int.emod_emod _ _

private theorem distinct (m a x : Int) (ha : 1 < a) (small : 2*a < m*3) :
    (neighbours m a x).Nodup := by
  have sep (p q : Int) (h₁ : x-a ≤ p) (h₂ : p ≤ x+a)
      (h₃ : x-a ≤ q) (h₄ : q ≤ x+a) (h₅ : p ≠ q) :
      p % (m*3) ≠ q % (m*3) := by
    intro h
    have d := Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp h)
    have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs d (by omega)
    omega
  simp only [neighbours, List.nodup_cons, List.mem_cons,
    List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true, not_false_eq_true]
  repeat' first | constructor | apply sep <;> omega

private theorem injectiveList (l : List Int) (g : Int → Int) (nd : l.Nodup)
    (inj : ∀ p q, g p = g q → p ∈ l → q ∈ l → p = q) : (l.map g).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a l ih =>
    rw [List.nodup_cons] at nd
    rw [List.map_cons, List.nodup_cons]
    constructor
    · intro h
      obtain ⟨x, hx, eq⟩ := List.mem_map.mp h
      have := inj x a eq (List.mem_cons_of_mem _ hx) (by simp)
      exact nd.1 (this ▸ hx)
    · exact ih nd.2 (fun p q h hp hq => inj p q h
        (List.mem_cons_of_mem _ hp) (List.mem_cons_of_mem _ hq))

private theorem matching {m a b : Int} (ha : 1 < a) (sa : 2*a < m*3)
    (hb : 1 < b) (sb : 2*b < m*3) (f : Int → Int) (iso : Relabel m a b f) (x : Int) :
    ((neighbours m a x).map (fun z => f z % (m*3))).Perm (neighbours m b (f x)) := by
  have h₁ : ((neighbours m a x).map (fun z => f z % (m*3))).Nodup := by
    have sep (p q : Int) (h : f p % (m*3) = f q % (m*3))
        (hp : p ∈ neighbours m a x) (hq : q ∈ neighbours m a x) : p = q := by
      have := (iso.same p q).mp h
      simpa only [canonical m a x p hp, canonical m a x q hq] using this
    exact injectiveList _ _ (distinct m a x ha sa) sep
  have h₂ : (neighbours m b (f x)).Nodup := by
    exact distinct m b (f x) hb sb
  apply (List.perm_ext_iff_of_nodup h₁ h₂).mpr
  intro y
  rw [List.mem_map]
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact (iso.edges x v).mp (by unfold adjacent; rwa [canonical _ _ _ _ hv])
  · intro hy
    obtain ⟨v, hv⟩ := iso.onto y
    rw [canonical m b (f x) y hy] at hv
    have hx := (iso.edges x v).mpr (by unfold adjacent; rwa [hv])
    exact ⟨v % (m*3), hx, ((iso.same _ _).mpr (Int.emod_emod _ _)).trans hv⟩

private theorem sum_perm (s t : List Int) (p : s.Perm t) : s.sum = t.sum := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp only [List.sum_cons, ih]
  | swap => simp only [List.sum_cons]; omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem periodic (m a : Int) (k : Nat) (x y : Int)
    (h : x % (m*3) = y % (m*3)) : walks m a k x = walks m a k y := by
  induction k generalizing x y with
  | zero => simp only [walks, h]
  | succ k ih =>
    have plus (b : Int) : walks m a k (x+b) = walks m a k (y+b) := by
      apply ih
      rw [Int.add_emod, h, ← Int.add_emod]
    have minus (b : Int) : walks m a k (x-b) = walks m a k (y-b) := by
      apply ih
      rw [Int.sub_emod, h, ← Int.sub_emod]
    rw [walks, walks, plus, plus, minus, minus]

private theorem expand (m a : Int) (k : Nat) (x y : Int) :
    walks m a (k+1) (x-y) =
      ((neighbours m a x).map (fun z => walks m a k (z-y))).sum := by
  have shift (u : Int) : walks m a k (u % (m*3) - y) = walks m a k (u-y) := by
    apply periodic
    rw [Int.sub_emod, Int.emod_emod, ← Int.sub_emod]
  simp only [walks, neighbours, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, shift]
  rw [show x+1-y=x-y+1 by omega, show x-1-y=x-y-1 by omega,
      show x+a-y=x-y+a by omega, show x-a-y=x-y-a by omega]
  omega

/-- An arbitrary relabelling preserves the counts, even if 0 moves. -/
theorem preserves {m a b : Int} (ha : 1 < a) (sa : 2*a < m*3)
    (hb : 1 < b) (sb : 2*b < m*3) (f : Int → Int) (iso : Relabel m a b f)
    (k : Nat) (x y : Int) :
    walks m a k (x-y) = walks m b k (f x-f y) := by
  induction k generalizing x with
  | zero =>
    simp only [walks, ← Int.emod_eq_emod_iff_emod_sub_eq_zero, iso.same]
  | succ k ih =>
    have shift (z : Int) :
        walks m b k (f z % (m*3) - f y) = walks m b k (f z - f y) := by
      apply periodic
      rw [Int.sub_emod, Int.emod_emod, ← Int.sub_emod]
    have eq := matching ha sa hb sb f iso x
    have he := sum_perm _ _ (eq.map (fun z => walks m b k (z-f y)))
    rw [expand, expand, ← he]
    simp only [List.map_map, Function.comp_def, shift, ih]

/-- Both clocks have edges of length one. No bijection of their residues
can preserve adjacency, even though every return count through limit agrees. -/
theorem different_clocks (limit : Nat) :
    ∃ m : Nat, 7 ≤ m ∧ m % 2 = 1 ∧ limit < m ∧
      (∀ k : Nat, k ≤ limit → walks m (m-1) k 0 = walks m (m+1) k 0) ∧
      ¬ ∃ f : Int → Int, Relabel m (m-1) (m+1) f := by
  obtain ⟨m, hm, ho, hl, agree, differ⟩ := no_uniform_bound limit
  refine ⟨m, hm, ho, hl, agree, ?_⟩
  rintro ⟨f, h⟩
  have same := preserves (by omega) (by omega) (by omega) (by omega) f h m 0 0
  simp only [Int.sub_self] at same
  omega

end ClockHorizon
