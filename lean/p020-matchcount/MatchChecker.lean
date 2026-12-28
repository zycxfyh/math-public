import MatchTransport
namespace MatchingCount
set_option maxRecDepth 100000

def posAt {m : Nat} (p : List (Key m)) (x : Key m) : Key m := p[x.val]?.getD x
def allKeys (m : Nat) : List (Key m) := List.finRange (2*m)
theorem mem_keys {m : Nat} (x : Key m) : x ∈ allKeys m := by simp [allKeys]

def injCheck {m : Nat} (p : List (Key m)) : Bool :=
  (allKeys m).all fun a => (allKeys m).all fun b => posAt p a != posAt p b || a == b
theorem inj_sound {m : Nat} {p : List (Key m)} (h : injCheck p = true) : Function.Injective (posAt p) := by
  intro a b hab
  have h1 := List.all_eq_true.mp h a (mem_keys a)
  have h2 := List.all_eq_true.mp h1 b (mem_keys b)
  simpa [hab] using h2

def pairCheck {m : Nat} (p : List (Key m)) : Bool :=
  (List.finRange m).all fun i => pairOf (posAt p (left i)) == pairOf (posAt p (right i))
theorem pair_sound {m : Nat} {p : List (Key m)} (h : pairCheck p = true) : PairPreserving (posAt p) := by
  intro i
  simpa using List.all_eq_true.mp h i (by simp)

def legalCheck {m : Nat} (k : Key m) (ann : Option Nat) (p : List (Key m)) : Bool :=
  injCheck p && match ann with
  | none => true
  | some r => decide (pairCount (posAt p) k = r)
theorem legal_sound {m : Nat} {k : Key m} {ann : Option Nat} {p : List (Key m)}
    (h : legalCheck k ann p = true) : Legal k ann (posAt p) := by
  simp only [legalCheck,Bool.and_eq_true] at h
  refine ⟨inj_sound h.1,?_⟩
  cases ann <;> simpa using h.2

def respectsCheck {m : Nat} (p : List (Key m)) (cs : State m) : Bool :=
  cs.all fun c => decide (posAt p c.1 < posAt p c.2)
theorem respects_sound {m : Nat} {p : List (Key m)} {cs : State m}
    (h : respectsCheck p cs = true) : Respects (posAt p) cs := by
  intro c hc
  exact decide_eq_true_eq.mp (List.all_eq_true.mp h c hc)

inductive Choice (m : Nat) where
  | known
  | ref (yes : Bool) (index : Nat) (rel : List (Key m))
structure Row (m : Nat) where
  cs : State m
  d : Nat
  w1 : List (Key m)
  w2 : List (Key m)
  branches : List (Constraint m × Choice m)

def defaultRow (m : Nat) : Row m := ⟨[],0,[],[],[]⟩
def rowAt {m : Nat} (rs : Nat → Row m) (i : Nat) : Row m := rs i

def leafCheck {m : Nat} (k : Key m) (ann : Option Nat) (r : Row m) : Bool :=
  legalCheck k ann r.w1 && legalCheck k ann r.w2 &&
  respectsCheck r.w1 r.cs && respectsCheck r.w2 r.cs &&
  (allKeys m).all fun x => posAt r.w1 x != k || posAt r.w2 x != k
theorem leaf_sound {m : Nat} {k : Key m} {ann : Option Nat} {r : Row m}
    (h : leafCheck k ann r = true) : LeafFail k ann r.cs := by
  simp only [leafCheck,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨h1,h2⟩,hc1⟩,hc2⟩,hn⟩ := h
  intro x
  have h' := List.all_eq_true.mp hn x (mem_keys x)
  simp at h'
  rcases h' with h'|h'
  · exact ⟨posAt r.w1,legal_sound h1,respects_sound hc1,h'⟩
  · exact ⟨posAt r.w2,legal_sound h2,respects_sound hc2,h'⟩

def relCheck {m : Nat} (ann : Option Nat) (s : List (Key m)) : Bool :=
  injCheck s && (ann.isNone || pairCheck s)
theorem rel_sound {m : Nat} {ann : Option Nat} {s : List (Key m)}
    (h : relCheck ann s = true) :
    Function.Injective (posAt s) ∧ (ann = none ∨ PairPreserving (posAt s)) := by
  simp only [relCheck,Bool.and_eq_true,Bool.or_eq_true] at h
  refine ⟨inj_sound h.1,?_⟩
  rcases h.2 with h|h
  · left; cases ann <;> simp_all
  · exact Or.inr (pair_sound h)

def branchCheck {m : Nat} (ann : Option Nat) (rs : Nat → Row m) (i : Nat)
    (a b : Key m) : Choice m → Bool
  | .known => (rowAt rs i).cs.contains (a,b) || (rowAt rs i).cs.contains (b,a)
  | .ref yes j s =>
    let parent := rowAt rs i
    let child := rowAt rs j
    decide (j < i) && decide (child.d+1 = parent.d) && relCheck ann s &&
      ((if yes then (a,b) else (b,a)) :: parent.cs).all
        (fun c => child.cs.contains (posAt s c.1, posAt s c.2))

theorem branch_check_sound {m : Nat} {k : Key m} {ann : Option Nat} {rs : Nat → Row m}
    {i : Nat} {a b : Key m} {d : Nat} (hd : (rowAt rs i).d = d+1)
    (hprev : ∀ j < i, Lower k ann (rowAt rs j).cs (rowAt rs j).d)
    (c : Choice m) (h : branchCheck ann rs i a b c = true) :
    Branch k ann (rowAt rs i).cs d a b := by
  cases c with
  | known =>
    left
    simpa [branchCheck,Bool.or_eq_true] using h
  | ref yes j s =>
    simp only [branchCheck,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨⟨hj,hdj⟩,hs⟩,hm⟩ := h
    obtain ⟨hi,hp⟩ := rel_sound hs
    have hchild := hprev j hj
    have hdd : (rowAt rs j).d = d := by omega
    rw [hdd] at hchild
    have hsub : ∀ c ∈ (if yes then (a,b) else (b,a)) :: (rowAt rs i).cs,
        (posAt s c.1,posAt s c.2) ∈ (rowAt rs j).cs := by
      intro c hc
      simpa using List.all_eq_true.mp hm c hc
    have ht := lower_transport (posAt s) hi hp hsub hchild
    cases yes
    · exact Or.inr (Or.inr ht)
    · exact Or.inr (Or.inl ht)

def checkRow {m : Nat} (k : Key m) (ann : Option Nat) (rs : Nat → Row m) (i : Nat) : Bool :=
  let r := rowAt rs i
  leafCheck k ann r && (if r.d == 0 then true else
    (allKeys m).all fun a => (allKeys m).all fun b =>
      !decide (a<b) || r.branches.any fun c =>
        c.1 == (a,b) && branchCheck ann rs i a b c.2)

theorem row_sound {m : Nat} {k : Key m} {ann : Option Nat} {rs : Nat → Row m} {i : Nat}
    (hprev : ∀ j < i, Lower k ann (rowAt rs j).cs (rowAt rs j).d)
    (h : checkRow k ann rs i = true) :
    Lower k ann (rowAt rs i).cs (rowAt rs i).d := by
  simp only [checkRow,Bool.and_eq_true] at h
  have hl := leaf_sound h.1
  cases hd : (rowAt rs i).d with
  | zero => exact lower_zero hl
  | succ d =>
    have hb : ∀ a b : Key m, a < b → Branch k ann (rowAt rs i).cs d a b := by
      intro a b hab
      have hh := h.2
      simp [hd] at hh
      have h2 := hh a (mem_keys a) b (mem_keys b)
      simp [hab,not_le_of_gt hab] at h2
      obtain ⟨c,hc,hc'⟩ := h2
      exact branch_check_sound hd hprev c hc'
    exact lower_step hl hb

theorem all_sound {m : Nat} {k : Key m} {ann : Option Nat} {rs : Nat → Row m}
    {N : Nat} (h : ∀ i < N, checkRow k ann rs i = true) :
    ∀ i < N, Lower k ann (rowAt rs i).cs (rowAt rs i).d := by
  intro i hi
  induction i using Nat.strong_induction_on with
  | ind i ih => exact row_sound (fun j hj => ih j hj (hj.trans hi)) (h i hi)

def checkRange {m : Nat} (k : Key m) (ann : Option Nat) (rs : Nat → Row m) (start len : Nat) : Bool :=
  (List.range len).all fun i => checkRow k ann rs (start+i)
theorem range_sound {m : Nat} {k : Key m} {ann : Option Nat} {rs : Nat → Row m}
    {start len i : Nat} (h : checkRange k ann rs start len = true)
    (ha : start ≤ i) (hb : i < start+len) : checkRow k ann rs i = true := by
  have hh := List.all_eq_true.mp h (i-start) (List.mem_range.mpr (by omega))
  rw [show start+(i-start)=i by omega] at hh
  exact hh
end MatchingCount




