import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.GroupTheory.Perm.Finite
import Mathlib.Tactic
namespace MatchingCount
abbrev Key (m : Nat) := Fin (2*m)
abbrev Order (m : Nat) := Key m → Key m
abbrev Constraint (m : Nat) := Key m × Key m
abbrev State (m : Nat) := List (Constraint m)

def left {m : Nat} (j : Fin m) : Key m := ⟨2*j.val,by omega⟩
def right {m : Nat} (j : Fin m) : Key m := ⟨2*j.val+1,by omega⟩
def pairOf {m : Nat} (x : Key m) : Fin m := ⟨x.val/2,by omega⟩

def pairCount {m : Nat} (p : Order m) (k : Key m) : Nat :=
  (Finset.univ.filter fun j : Fin m => p (left j) ≤ k ∧ p (right j) ≤ k).card

def Legal {m : Nat} (k : Key m) (ann : Option Nat) (p : Order m) : Prop :=
  Function.Injective p ∧ match ann with
  | none => True
  | some r => pairCount p k = r

def Respects {m : Nat} (p : Order m) (cs : State m) : Prop :=
  ∀ c ∈ cs, p c.1 < p c.2

inductive Tree (m : Nat) where
  | leaf (x : Key m)
  | ask (a b : Key m) (yes no : Tree m)


def height {m : Nat} : Tree m → Nat
  | .leaf _ => 0
  | .ask _ _ y n => max (height y) (height n)+1

def eval {m : Nat} (p : Order m) : Tree m → Key m
  | .leaf x => x
  | .ask a b y n => if p a < p b then eval p y else eval p n

def Correct {m : Nat} (k : Key m) (ann : Option Nat) (cs : State m) (t : Tree m) : Prop :=
  ∀ p, Legal k ann p → Respects p cs → p (eval p t) = k

def Lower {m : Nat} (k : Key m) (ann : Option Nat) (cs : State m) (d : Nat) : Prop :=
  ∀ t : Tree m, height t ≤ d → ¬ Correct k ann cs t

def LeafFail {m : Nat} (k : Key m) (ann : Option Nat) (cs : State m) : Prop :=
  ∀ x : Key m, ∃ p, Legal k ann p ∧ Respects p cs ∧ p x ≠ k

theorem lower_zero {m : Nat} {k : Key m} {ann : Option Nat} {cs : State m}
    (h : LeafFail k ann cs) : Lower k ann cs 0 := by
  intro t ht hc
  cases t with
  | leaf x =>
    obtain ⟨p,hp,hcs,hn⟩ := h x
    exact hn (hc p hp hcs)
  | ask a b y n => simp [height] at ht

def Branch {m : Nat} (k : Key m) (ann : Option Nat) (cs : State m) (d : Nat) (a b : Key m) : Prop :=
  ((a,b) ∈ cs ∨ (b,a) ∈ cs) ∨
  Lower k ann ((a,b)::cs) d ∨ Lower k ann ((b,a)::cs) d

theorem branch_sym {m : Nat} {k : Key m} {ann : Option Nat} {cs : State m} {d : Nat} {a b : Key m} :
    Branch k ann cs d a b → Branch k ann cs d b a := by
  unfold Branch
  tauto

theorem lower_step {m : Nat} {k : Key m} {ann : Option Nat} {cs : State m} {d : Nat}
    (hl : LeafFail k ann cs)
    (hb : ∀ a b : Key m, a < b → Branch k ann cs d a b) : Lower k ann cs (d+1) := by
  intro t
  induction t with
  | leaf x =>
    intro ht hc
    obtain ⟨p,hp,hcs,hn⟩ := hl x
    exact hn (hc p hp hcs)
  | ask a b y n iy inn =>
    intro ht hc
    have hy : height y ≤ d := by simp [height] at ht; omega
    have hn : height n ≤ d := by simp [height] at ht; omega
    by_cases he : a = b
    · apply inn (by omega)
      intro p hp hc'
      simpa [eval,he] using hc p hp hc'
    have hbranch : Branch k ann cs d a b := by
      rcases lt_or_gt_of_ne he with h|h
      · exact hb a b h
      · exact branch_sym (hb b a h)
    rcases hbranch with (h1|h2)|h1|h2
    · apply iy (by omega)
      intro p hp hc'
      simpa [eval,hc' _ h1] using hc p hp hc'
    · apply inn (by omega)
      intro p hp hc'
      have hlt := hc' _ h2
      simpa [eval,not_lt_of_ge (le_of_lt hlt)] using hc p hp hc'
    · apply h1 y hy
      intro p hp hcs
      have hh : p a < p b := hcs (a,b) (by simp)
      have hcs' : Respects p cs := fun c h => hcs c (by simp [h])
      simpa [eval,hh] using hc p hp hcs'
    · apply h2 n hn
      intro p hp hcs
      have hh : p b < p a := hcs (b,a) (by simp)
      have hcs' : Respects p cs := fun c h => hcs c (by simp [h])
      simpa [eval,not_lt_of_ge (le_of_lt hh)] using hc p hp hcs'

def rename {m : Nat} (s : Key m → Key m) : Tree m → Tree m
  | .leaf x => .leaf (s x)
  | .ask a b y n => .ask (s a) (s b) (rename s y) (rename s n)

theorem height_rename {m : Nat} (s : Key m → Key m) (t : Tree m) :
    height (rename s t) = height t := by induction t <;> simp_all [rename,height]
theorem eval_rename {m : Nat} (s : Key m → Key m) (p : Order m) (t : Tree m) :
    eval p (rename s t) = s (eval (p ∘ s) t) := by
  induction t with
  | leaf x => rfl
  | ask a b y n iy inn =>
    by_cases h : p (s a) < p (s b) <;> simp [rename,eval,Function.comp_def,h,iy,inn]

def PairPreserving {m : Nat} (s : Key m → Key m) : Prop :=
  ∀ i : Fin m, pairOf (s (left i)) = pairOf (s (right i))

theorem pair_same {m : Nat} (x : Key m) :
    x = left (pairOf x) ∨ x = right (pairOf x) := by
  have h : x.val % 2 = 0 ∨ x.val % 2 = 1 := by omega
  rcases h with h|h
  · left; apply Fin.ext; simp [left,pairOf]; omega
  · right; apply Fin.ext; simp [right,pairOf]; omega

theorem pair_distinct {m : Nat} (i : Fin m) : left i ≠ right i := by
  intro h
  have he := congrArg Fin.val h
  simp [left,right] at he

theorem pair_left_inj {m : Nat} : Function.Injective (@left m) := by
  intro i j h
  have he := congrArg Fin.val h
  apply Fin.ext
  simp [left] at he
  omega

theorem pair_images {m : Nat} {s : Key m → Key m}
    (hi : Function.Injective s) (hp : PairPreserving s) (i : Fin m) :
    let j := pairOf (s (left i))
    (s (left i) = left j ∧ s (right i) = right j) ∨
    (s (left i) = right j ∧ s (right i) = left j) := by
  dsimp
  have h1 := pair_same (s (left i))
  have h2 := pair_same (s (right i))
  rw [← hp i] at h2
  rcases h1 with h1|h1 <;> rcases h2 with h2|h2
  · exact False.elim (pair_distinct i (hi (h1.trans h2.symm)))
  · exact Or.inl ⟨h1,h2⟩
  · exact Or.inr ⟨h1,h2⟩
  · exact False.elim (pair_distinct i (hi (h1.trans h2.symm)))

theorem pair_perm_inj {m : Nat} {s : Key m → Key m} (hi : Function.Injective s)
    (hp : PairPreserving s) : Function.Injective (fun i : Fin m => pairOf (s (left i))) := by
  intro i j he
  have h1 := pair_images hi hp i
  have h2 := pair_images hi hp j
  dsimp at h1 h2
  change pairOf (s (left i)) = pairOf (s (left j)) at he
  rw [← he] at h2
  rcases h1 with h1|h1 <;> rcases h2 with h2|h2
  · exact pair_left_inj (hi (h1.1.trans h2.1.symm))
  · have h := congrArg Fin.val (hi (h1.1.trans h2.2.symm)); apply Fin.ext; simp [left,right] at h; omega
  · have h := congrArg Fin.val (hi (h1.2.trans h2.1.symm)); apply Fin.ext; simp [left,right] at h; omega
  · exact pair_left_inj (hi (h1.1.trans h2.1.symm))
end MatchingCount


