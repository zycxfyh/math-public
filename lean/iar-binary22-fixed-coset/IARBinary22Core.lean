import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases

namespace IARBinary22
open scoped BigOperators

abbrev Word := Fin 22 → Bool
abbrev Oct := Fin 8
abbrev Bucket := Fin 4
def bx (a b : Bool) : Bool := a != b
def dot (h t : Oct) : Bool :=
  bx (bx (h.val.testBit 0 && t.val.testBit 0)
    (h.val.testBit 1 && t.val.testBit 1))
    (h.val.testBit 2 && t.val.testBit 2)
def hXor (h k : Oct) : Oct :=
  ⟨(h.val ^^^ k.val) % 8, Nat.mod_lt _ (by decide)⟩
def seed (j : Oct) (i : Fin 22) : Bool :=
  (#[0,374113,712945,1419921,1605185,2169795,2708645,3457443] : Array Nat)[j.val]!.testBit (21-i.val)
def typ (i : Fin 22) : Oct :=
  (#[7,7,7,3,3,5,5,1,1,1,6,6,2,2,2,4,4,4,1,2,4,7] : Array Oct)[i.val]!
def big (b : Bucket) : Oct := (#[1,2,4,7] : Array Oct)[b.val]!
def pos (b : Bucket) (k : Fin 4) : Fin 22 :=
  (#[7,8,9,18,12,13,14,19,15,16,17,20,0,1,2,21] : Array (Fin 22))[4*b.val+k.val]!
def shift (h : Oct) (x : Word) : Word := fun i => bx (x i) (dot h (typ i))
def codeword (j h : Oct) : Word := shift h (seed j)
def dist (x y : Word) : Nat := ∑ i : Fin 22, if bx (x i) (y i) then 1 else 0
def SafeAfter (j : Oct) (x : Word) : Prop :=
  ∀ l : Oct, l ≠ j → ∀ h : Oct, 10 ≤ dist x (codeword l h)
def hset (b : Bucket) (s : Bool) : Finset Oct :=
  Finset.univ.filter (fun h => dot h (big b) = s)

theorem dot_add : ∀ h k t : Oct, dot (hXor h k) t = bx (dot h t) (dot k t) := by decide +kernel
theorem shift_inv (h : Oct) (x : Word) : shift h (shift h x) = x := by
  funext i
  unfold shift
  cases x i <;> cases dot h (typ i) <;> rfl

theorem shift_dist (h k l : Oct) (x : Word) :
    dist (shift h x) (codeword l k) = dist x (codeword l (hXor h k)) := by
  unfold dist
  apply Finset.sum_congr rfl
  intro i _
  have hv : ∀ a b c d : Bool, bx (bx a b) (bx c d) = bx a (bx c (bx b d)) := by decide +kernel
  have hh : bx (shift h x i) (codeword l k i) =
      bx (x i) (codeword l (hXor h k) i) := by
    simp only [shift, codeword, dot_add]
    exact hv _ _ _ _
  exact congrArg (fun b : Bool => if b then (1 : Nat) else 0) hh

theorem safe_shift {j : Oct} {x : Word} (h : Oct) (hs : SafeAfter j x) :
    SafeAfter j (shift h x) := by
  intro l hl k
  rw [shift_dist]
  exact hs l hl (hXor h k)

theorem pos_cover : ∀ b : Bucket, ∀ i : Fin 22, typ i = big b →
    ∃ k : Fin 4, pos b k = i := by decide +kernel
theorem projection_cover : ∀ b : Bucket, ∀ a c d e : Bool,
    ∃ l : Oct, ∃ s : Bool,
       bx a (seed l (pos b 0)) = s ∧ bx c (seed l (pos b 1)) = s ∧
       bx d (seed l (pos b 2)) = s ∧ bx e (seed l (pos b 3)) = s := by decide +kernel
theorem bucket_match (x : Word) (b : Bucket) : ∃ l : Oct, ∃ s : Bool,
    ∀ i, typ i = big b → bx (x i) (seed l i) = s := by
  obtain ⟨l,s,h0,h1,h2,h3⟩ := projection_cover b (x (pos b 0)) (x (pos b 1))
    (x (pos b 2)) (x (pos b 3))
  refine ⟨l,s,?_⟩
  intro i hi
  obtain ⟨k,rfl⟩ := pos_cover b i hi
  fin_cases k
  · exact h0
  · exact h1
  · exact h2
  · exact h3
theorem hset_card : ∀ b : Bucket, ∀ s : Bool, (hset b s).card = 4 := by decide +kernel
theorem cross_half : ∀ b : Bucket, ∀ s v : Bool, ∀ i : Fin 22,
    typ i ≠ big b → (∑ h ∈ hset b s, if bx v (dot h (typ i)) then (1:Nat) else 0) = 2 := by decide +kernel
theorem other_sum : ∀ b : Bucket,
    (∑ i : Fin 22, if typ i = big b then (0:Nat) else 2) = 36 := by decide +kernel

theorem metric_bit (a b c : Bool) : bx a (bx b c) = bx (bx a b) c := by
  cases a <;> cases b <;> cases c <;> rfl

theorem bucket_near (x : Word) (b : Bucket) (l : Oct) (s : Bool)
    (m : ∀ i, typ i = big b → bx (x i) (seed l i) = s) :
    ∃ h : Oct, dist x (codeword l h) < 10 := by
  have total : ∑ h ∈ hset b s, dist x (codeword l h) = 36 := by
    unfold dist
    rw [Finset.sum_comm]
    rw [← other_sum b]
    apply Finset.sum_congr rfl
    intro i _
    simp only [codeword, shift, metric_bit]
    split
    next hi =>
      apply Finset.sum_eq_zero
      intro h hh
      have hv : dot h (big b) = s := (Finset.mem_filter.mp hh).2
      rw [m i hi, hi, hv]
      cases s <;> rfl
    next hi => exact cross_half b s (bx (x i) (seed l i)) i hi
  by_contra hn
  have hn' : ∀ h : Oct, 10 ≤ dist x (codeword l h) := fun h => Nat.le_of_not_lt (fun hh => hn ⟨h,hh⟩)
  have lb : (∑ h ∈ hset b s, (10:Nat)) ≤ ∑ h ∈ hset b s, dist x (codeword l h) :=
    Finset.sum_le_sum (fun h _ => hn' h)
  simp [hset_card, total] at lb
theorem safe_match {j : Oct} {x : Word} (hs : SafeAfter j x) (b : Bucket) :
    ∃ s : Bool, ∀ i, typ i = big b → bx (x i) (seed j i) = s := by
  obtain ⟨l,s,m⟩ := bucket_match x b
  obtain ⟨h,hh⟩ := bucket_near x b l s m
  have eq : l = j := by
    by_contra ne
    exact Nat.not_lt_of_ge (hs l ne h) hh
  subst l
  exact ⟨s,m⟩

def comb (a b c : Bool) : Oct :=
  ⟨(if a then 1 else 0)+(if b then 2 else 0)+(if c then 4 else 0), by
    cases a <;> cases b <;> cases c <;> decide⟩
theorem comb_spec : ∀ a b c : Bool,
    dot (comb a b c) (big 0) = a ∧ dot (comb a b c) (big 1) = b ∧
    dot (comb a b c) (big 2) = c := by decide +kernel

theorem relative_shift (h : Oct) (x : Word) (j : Oct) (i : Fin 22) :
    bx (shift h x i) (seed j i) = bx (bx (x i) (seed j i)) (dot h (typ i)) := by
  unfold shift
  cases x i <;> cases seed j i <;> cases dot h (typ i) <;> rfl

def slot (i : Fin 22) : Option (Fin 7) :=
  (#[some 6,some 6,some 6,some 0,some 1,some 2,some 3,none,none,none,some 4,some 5,none,none,none,none,none,none,none,none,none,some 6] : Array (Option (Fin 7)))[i.val]!
def exemplar (k : Fin 7) : Fin 22 := (#[3,4,5,6,10,11,0] : Array (Fin 22))[k.val]!
def residual (u : Fin 128) (i : Fin 22) : Bool :=
  match slot i with
  | none => false
  | some k => u.val.testBit k.val
def candidate (j : Oct) (u : Fin 128) : Word := fun i => bx (seed j i) (residual u i)
theorem slot_spec : ∀ i : Fin 22,
    match slot i with
    | none => typ i = big 0 ∨ typ i = big 1 ∨ typ i = big 2
    | some k => if k = 6 then typ i = big 3 else i = exemplar k := by
  intro i
  have hn : ∀ z : Fin 22, slot z = none →
      typ z = big 0 ∨ typ z = big 1 ∨ typ z = big 2 := by decide +kernel
  have h6 : ∀ z : Fin 22, slot z = some 6 → typ z = big 3 := by decide +kernel
  have ho : ∀ z : Fin 22, ∀ k : Fin 7, slot z = some k → k ≠ 6 →
      z = exemplar k := by decide +kernel
  cases he : slot i with
  | none => exact hn i he
  | some k =>
    change (if k = 6 then typ i = big 3 else i = exemplar k)
    by_cases hk : k = 6
    · subst k
      simp only [if_pos rfl]
      exact h6 i he
    · simp only [if_neg hk]
      exact ho i k he hk
theorem bits_cover : ∀ a b c d e f g : Bool, ∃ u : Fin 128,
    u.val.testBit 0 = a ∧ u.val.testBit 1 = b ∧ u.val.testBit 2 = c ∧
    u.val.testBit 3 = d ∧ u.val.testBit 4 = e ∧ u.val.testBit 5 = f ∧
    u.val.testBit 6 = g := by
  intro a b c d e f g
  refine ⟨⟨(if a then 1 else 0) + (if b then 2 else 0) + (if c then 4 else 0) +
      (if d then 8 else 0) + (if e then 16 else 0) + (if f then 32 else 0) +
      (if g then 64 else 0), by
        cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> cases g <;> decide⟩, ?_⟩
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> cases g <;> decide +kernel

theorem residual_complete (v : Word)
    (zero : ∀ i, typ i = big 0 ∨ typ i = big 1 ∨ typ i = big 2 → v i = false)
    (same : ∀ i, typ i = big 3 → v i = v (exemplar 6)) :
    ∃ u : Fin 128, v = residual u := by
  obtain ⟨u,h0,h1,h2,h3,h4,h5,h6⟩ := bits_cover
    (v (exemplar 0)) (v (exemplar 1)) (v (exemplar 2)) (v (exemplar 3))
    (v (exemplar 4)) (v (exemplar 5)) (v (exemplar 6))
  have hb : ∀ k : Fin 7, u.val.testBit k.val = v (exemplar k) := by
    intro k
    fin_cases k
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact h5
    · exact h6
  refine ⟨u,?_⟩
  funext i
  have hv := slot_spec i
  cases he : slot i with
  | none =>
    simp only [he] at hv
    simpa [residual, he] using zero i hv
  | some k =>
    simp only [he] at hv
    simp only [residual, he, hb]
    split at hv
    next hk =>
      subst k
      exact same i hv
    next _ => rw [hv]

theorem normalize {j : Oct} {x : Word} (hs : SafeAfter j x) :
    ∃ h : Oct, ∃ u : Fin 128, shift h x = candidate j u := by
  obtain ⟨a,ha⟩ := safe_match hs 0
  obtain ⟨b,hb⟩ := safe_match hs 1
  obtain ⟨c,hc⟩ := safe_match hs 2
  obtain ⟨d,hd⟩ := safe_match hs 3
  let h := comb a b c
  obtain ⟨h0,h1,h2⟩ := comb_spec a b c
  let v : Word := fun i => bx (shift h x i) (seed j i)
  have z : ∀ i, typ i = big 0 ∨ typ i = big 1 ∨ typ i = big 2 → v i = false := by
    intro i hi
    change bx (shift h x i) (seed j i) = false
    rw [relative_shift]
    rcases hi with hi|hi|hi
    · rw [ha i hi,hi]; change bx a (dot (comb a b c) (big 0)) = false
      rw [h0]; cases a <;> rfl
    · rw [hb i hi,hi]; change bx b (dot (comb a b c) (big 1)) = false
      rw [h1]; cases b <;> rfl
    · rw [hc i hi,hi]; change bx c (dot (comb a b c) (big 2)) = false
      rw [h2]; cases c <;> rfl
  have same : ∀ i, typ i = big 3 → v i = v (exemplar 6) := by
    intro i hi
    have he : typ (exemplar 6) = big 3 := by decide
    change bx (shift h x i) (seed j i) = bx (shift h x (exemplar 6)) (seed j (exemplar 6))
    rw [relative_shift, relative_shift, hd i hi, hd _ he, hi, he]
  obtain ⟨u,hu⟩ := residual_complete v z same
  refine ⟨h,u,?_⟩
  funext i
  have hh := congrFun hu i
  change bx (shift h x i) (seed j i) = residual u i at hh
  unfold candidate
  cases hsx : shift h x i <;> cases hsj : seed j i <;> cases hru : residual u i <;>
    simp [hsx,hsj,hru,bx] at hh ⊢

theorem residual_zero : ∀ i : Fin 22, residual 0 i = false := by decide +kernel
theorem candidate_zero (j : Oct) : candidate j 0 = seed j := by
  funext i
  rw [candidate, residual_zero]
  cases seed j i <;> rfl
theorem seed_cross : ∀ j l k : Oct, j ≠ l → 10 ≤ dist (seed j) (codeword l k) := by decide +kernel

end IARBinary22
