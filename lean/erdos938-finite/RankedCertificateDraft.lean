import ConsecutiveAPDraft

/-! UNCOMPILED rank-index certificate alternative. No global mergeSort.
    The external rank generator is not trusted. Each lookup has a proof of
    genuine membership; reverse witnesses prove every listed value powerful
    and in range, avoiding cardinality-only reasoning. -/
namespace Erdos938Finite

inductive RankTree where
  | leaf (xs : List ℕ)
  | node (leftSize : ℕ) (left right : RankTree)

def RankTree.flatten : RankTree → List ℕ
  | .leaf xs => xs
  | .node _ l r => l.flatten++r.flatten

def RankTree.size : RankTree → ℕ
  | .leaf xs => xs.length
  | .node _ l r => l.size+r.size

theorem RankTree.size_eq_length (t : RankTree) : t.size=t.flatten.length := by
  induction t with
  | leaf xs => rfl
  | node _ l r hl hr => simp [RankTree.size,RankTree.flatten,hl,hr]

def RankTree.get? : RankTree → ℕ → Option ℕ
  | .leaf xs,i => xs[i]?
  | .node m l r,i => if i<m then l.get? i else r.get? (i-m)

/- Even a forged leftSize cannot introduce a false membership: the lookup
   always returns an actual leaf item. A separate size check is useful for
   exact conventional ranks but is NOT a hidden trust assumption. -/
theorem RankTree.get_sound {t : RankTree} {i n : ℕ} (h : t.get? i=some n) :
    n∈t.flatten := by
  induction t generalizing i with
  | leaf xs => exact List.mem_of_getElem? h
  | node m l r hl hr =>
    simp only [RankTree.get?] at h
    by_cases hi : i<m
    · exact List.mem_append.mpr (Or.inl (hl (by simpa [hi] using h)))
    · exact List.mem_append.mpr (Or.inr (hr (by simpa [hi] using h)))

def RankTree.shapeOK : RankTree → Bool
  | .leaf _ => true
  | .node m l r => decide (m=l.size) && (l.shapeOK && r.shapeOK)

/- Parallel lists are intentionally checked for exact length, not zipped with
   silent truncation. Divide the row outputs or indices into small chunks. -/
def rankOK (t : RankTree) : List ℕ → List ℕ → Bool
  | [],[] => true
  | v::vs,i::is => decide (t.get? i=some v) && rankOK t vs is
  | _,_ => false

theorem rank_sound {t : RankTree} {vs is : List ℕ}
    (ok : rankOK t vs is=true) {n : ℕ} (hm : n∈vs) : n∈t.flatten := by
  induction vs generalizing is with
  | nil => simp at hm
  | cons v vs ih =>
    cases is with
    | nil => simp [rankOK] at ok
    | cons i is =>
      simp only [rankOK,Bool.and_eq_true,decide_eq_true_eq] at ok
      rcases List.mem_cons.mp hm with e|hm
      · subst n; exact RankTree.get_sound ok.1
      · exact ih ok.2 hm

theorem rank_append {t : RankTree} {vs ws is js : List ℕ}
    (hv : rankOK t vs is=true) (hw : rankOK t ws js=true) :
    rankOK t (vs++ws) (is++js)=true := by
  induction vs generalizing is with
  | nil => cases is <;> simp [rankOK] at hv ⊢; exact hw
  | cons v vs ih =>
    cases is with
    | nil => simp [rankOK] at hv
    | cons i is =>
      simp only [rankOK,Bool.and_eq_true,decide_eq_true_eq,List.cons_append] at hv ⊢
      exact ⟨hv.1,ih hv.2⟩

/- Reverse certificate only needs positive a,b and exact a²b³ identity.
   Squarefree b is necessary for *uniqueness*, not for reverse powerfulness,
   so no repeated SF checking is required for this reverse pass. -/
def reverseOK (L U : ℕ) : List ℕ → List (ℕ×ℕ) → Bool
  | [],[] => true
  | n::ns,(a,b)::ps =>
      decide (L≤n ∧ n≤U ∧ 0<a ∧ 0<b ∧ point a b=n) && reverseOK L U ns ps
  | _,_ => false

theorem reverse_sound {L U : ℕ} {xs : List ℕ} {ps : List (ℕ×ℕ)}
    (ok : reverseOK L U xs ps=true) {n : ℕ} (hm : n∈xs) :
    L≤n ∧ n≤U ∧ Powerful n := by
  induction xs generalizing ps with
  | nil => simp at hm
  | cons v xs ih =>
    cases ps with
    | nil => simp [reverseOK] at ok
    | cons p ps =>
      rcases p with ⟨a,b⟩
      simp only [reverseOK,Bool.and_eq_true,decide_eq_true_eq] at ok
      rcases List.mem_cons.mp hm with e|hm
      · subst n
        refine ⟨ok.1.1,ok.1.2.1,?_⟩
        rw [←ok.1.2.2.2.2]
        exact point_powerful (by have := ok.1.2.2.1; omega) (by have := ok.1.2.2.2.1; omega)
      · exact ih ok.2 hm

inductive ReverseTree (L U : ℕ) : RankTree → Prop where
  | leaf {xs ps} : reverseOK L U xs ps=true → ReverseTree L U (.leaf xs)
  | node {m l r} : ReverseTree L U l → ReverseTree L U r →
      ReverseTree L U (.node m l r)

theorem ReverseTree.sound {L U : ℕ} {t : RankTree}
    (h : ReverseTree L U t) {n : ℕ} (hm : n∈t.flatten) :
    L≤n ∧ n≤U ∧ Powerful n := by
  induction h with
  | leaf h => exact reverse_sound h hm
  | node hl hr ihl ihr =>
    rcases List.mem_append.mp hm with hm|hm
    · exact ihl hm
    · exact ihr hm

def RankTree.scanTree : RankTree → State → Option State
  | .leaf xs,s => scan s xs
  | .node _ l r,s => (l.scanTree s).bind r.scanTree

theorem RankTree.scan_eq {t : RankTree} (s : State) :
    t.scanTree s=scan s t.flatten := by
  induction t generalizing s with
  | leaf xs => rfl
  | node m l r hl hr =>
    rw [RankTree.scanTree,RankTree.flatten,scan_append,hl]
    cases h : scan s l.flatten <;> simp [h,hr]

/- Exact row-cover obligation. The row checker must establish this for every
   integer row index, e.g. by List.range' and all on blocks of at most 256. -/
theorem ranked_complete {L U A B : ℕ} {rb ra : ℕ→Bounds} {t : RankTree}
    (hL : 0<L) (cut : U<point (A+1) (B+1))
    (hB : ∀ b, 1≤b → b≤B →
      bracketOK (fun a => point a b) L U 1 (rb b).lo (rb b).hi = true)
    (hA : ∀ a, 1≤a → a≤A →
      bracketOK (point a) L U (B+1) (ra a).lo (ra a).hi = true)
    (frB : ∀ b∈rowsB B, ∃ is,rankOK t (bValues b (rb b)) is=true)
    (frA : ∀ a∈rowsA A, ∃ is,rankOK t (aValues B a (ra a)) is=true)
    (reverse : ReverseTree L U t) (n : ℕ) :
    n∈t.flatten ↔ L≤n ∧ n≤U ∧ Powerful n := by
  constructor
  · exact reverse.sound
  · intro h
    have hv := (mem_values_iff hL cut hB hA n).mpr h
    simp only [values,List.mem_append,List.mem_flatMap] at hv
    rcases hv with ⟨b,hb,hn⟩|⟨a,ha,hn⟩
    · obtain ⟨is,ok⟩ := frB b hb
      exact rank_sound ok hn
    · obtain ⟨is,ok⟩ := frA a ha
      exact rank_sound ok hn

/-- Packed proof obligation payload for the original frozen interval.
    No original data are regenerated here. Once these explicit fields are
    proven by bounded kernel checks, the complete finite theorem follows. -/
structure Interval938Certificate where
  tree : RankTree
  rb : ℕ→Bounds
  ra : ℕ→Bounds
  bBounds : ∀ b, 1≤b → b≤6309 →
    bracketOK (fun a => point a b) 10000000000000000001 10001000000000000000
      1 (rb b).lo (rb b).hi=true
  aBounds : ∀ a, 1≤a → a≤6309 →
    bracketOK (point a) 10000000000000000001 10001000000000000000
      6310 (ra a).lo (ra a).hi=true
  forwardB : ∀ b∈rowsB 6309, ∃ is,rankOK tree (bValues b (rb b)) is=true
  forwardA : ∀ a∈rowsA 6309, ∃ is,rankOK tree (aValues 6309 a (ra a)) is=true
  reverse : ReverseTree 10000000000000000001 10001000000000000000 tree
  count : tree.size=343536
  out : State
  orderedAndAPFree : tree.scanTree .empty=some out

theorem ranked_interval_result (c : Interval938Certificate) :
    ∃ xs : List ℕ, xs.length=343536 ∧ xs.Pairwise (·<·) ∧
      (∀ n,n∈xs ↔ 10000000000000000001≤n ∧ n≤10001000000000000000 ∧ Powerful n) ∧
      (∀ x y z, 10000000000000000001≤x → z≤10001000000000000000 →
         NextPowerful x y → NextPowerful y z → x+z≠2*y) := by
  have complete := ranked_complete
    (L:=10000000000000000001) (U:=10001000000000000000) (A:=6309) (B:=6309)
    (by decide : 0<10000000000000000001)
    (by decide +kernel : 10001000000000000000<point (6309+1) (6309+1))
    c.bBounds c.aBounds c.forwardB c.forwardA c.reverse
  have checked : scan .empty c.tree.flatten=some c.out := by
    rw [←RankTree.scan_eq]
    exact c.orderedAndAPFree
  exact ⟨c.tree.flatten,by rw [←RankTree.size_eq_length]; exact c.count,
    scan_strict checked,complete,no_consecutive_ap_of_complete complete checked⟩

-- Negative control: omitted rank, out-of-range index, reversed witness mismatch.
example : rankOK (.leaf [1,4]) [1,4] [0]=false := by decide +kernel
example : rankOK (.leaf [1,4]) [4] [2]=false := by decide +kernel
example : rankOK (.leaf [1,4]) [4] [1]=true := by decide +kernel
example : reverseOK 1 9 [4,8] [(2,1),(1,2)]=true := by decide +kernel
example : reverseOK 1 9 [4,8] [(2,1),(2,2)]=false := by decide +kernel
#print axioms ranked_interval_result
end Erdos938Finite
