/- OPL295 Stage5: choose exactly a sufficiently long unmarked rank
   block and consume the existing native marker decoder. -/
import OPL295RankInsert
import Init.Data.Function

open scoped List
namespace OPL295

theorem tri_succ_le_square (q : Nat) : tri (q+1) ≤ q*q := by
  induction q with
  | zero => decide
  | succ q ih =>
    change tri (q+1)+(q+1) ≤ (q+1)*(q+1)
    simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]
    omega

theorem tri_add_one_lt_square (m : Nat) (hm : 2 ≤ m) :
    tri m + 1 < m*m := by
  cases m with
  | zero => omega
  | succ q =>
    have h := tri_succ_le_square q
    change tri (q+1)+1 < (q+1)*(q+1)
    simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]
    omega

theorem marker_budget (n r m : Nat) (hm : 2 ≤ m)
    (hhi : n ≤ tri m) (hbudget : m*(r+1) ≤ n+1) :
    r < m-1 := by
  have hsq := tri_add_one_lt_square m hm
  by_cases h : r < m-1
  · exact h
  · have hr : m ≤ r+1 := by omega
    have hmul : m*m ≤ m*(r+1) := Nat.mul_le_mul_left m hr
    omega

/-- Refine the actual long unmarked run to its first m−1 entries. -/
theorem exact_unmarked_block (l : List Nat) (hn : l.Nodup) (m : Nat)
    (hm : 2 ≤ m) (hbudget : m*(noninv l+1) ≤ l.length+1) :
    ∃ p b s : List Nat, l = p ++ b ++ s ∧ b.length=m-1 ∧
      (∀ x ∈ b, mark l x=false) := by
  obtain ⟨p,B,s,he,hB,hmark⟩ := long_unmarked_run l hn m hm hbudget
  refine ⟨p,B.take (m-1),B.drop (m-1) ++ s,?_,?_,?_⟩
  · calc
      l = p ++ B ++ s := he
      _ = p ++ (B.take (m-1) ++ B.drop (m-1)) ++ s := by
        rw [List.take_append_drop]
      _ = p ++ B.take (m-1) ++ (B.drop (m-1) ++ s) := by
        simp only [List.append_assoc]
  · have hlen := congrArg List.length (List.take_append_drop (m-1) B)
    simp only [List.length_append,List.length_drop] at hlen
    omega
  · intro x hx
    have hxB : x ∈ B.take (m-1) ++ B.drop (m-1) :=
      List.mem_append.mpr (Or.inl hx)
    rw [List.take_append_drop] at hxB
    exact hmark x hxB

/-- Literal computable reconstruction using the first threshold crossing.
    t is the marker tail length; no choice of input split is needed. -/
def decodeStrip (t : Nat) (w : List Nat) : List Nat :=
  let i := markerIndex t w
  (w.take i).map Nat.pred ++
    (List.range' ((w.drop i).head?.getD 0) t).reverse ++
    w.drop (i+t+1)

theorem decode_legal_marker (p : List Nat) (a : Nat) (tail s : List Nat)
    (hpM : DescendingAcross (shift p) (a :: tail))
    (hpS : DescendingAcross (shift p) s)
    (hMS : DescendingAcross (a :: tail) s)
    (hmin : ∀ y ∈ tail, a < y)
    (hbudget : noninv p < tail.length) :
    decodeStrip tail.length (shift p ++ (a :: tail) ++ s) =
      p ++ (List.range' a tail.length).reverse ++ s := by
  have h := recover_marker_parts p a tail s hpM hpS hMS hmin hbudget
  dsimp only at h
  dsimp only [decodeStrip]
  rw [h.1,h.2.1,h.2.2] <;> rfl

def NoninvWord (n r : Nat) :=
  {l : List Nat // List.Perm l (List.range n) ∧ Avoid1324 l ∧ noninv l=r}

/-- Every actual word in the strip has a legal larger word and the
    same fixed computable decoder recovers it. -/
theorem strip_replacement_exists (n r m : Nat)
    (hm : 2 ≤ m) (hlo : m-1 ≤ n) (hhi : n ≤ tri m)
    (hbudget : m*(r+1) ≤ n+1) (l : NoninvWord n r) :
    ∃ w : NoninvWord (n+1) (r+n),
      decodeStrip (m-1) w.val=l.val := by
  have hp := l.property.1
  have ha := l.property.2.1
  have hr := l.property.2.2
  have hlen : l.val.length=n := by simpa using hp.length_eq
  have hbgt : m*(noninv l.val+1) ≤ l.val.length+1 := by
    rw [hr,hlen]
    exact hbudget
  obtain ⟨p,b,s,he,hb,hmark⟩ :=
    exact_unmarked_block l.val (List.nodup_range.perm hp.symm) m hm hbgt
  rw [he] at hp ha hmark hr
  obtain ⟨tail,ht,hP,hA,hN,hpM,hpS,hMS,hmin,hB,hpN⟩ :=
    rank_replacement_exists p b s n m hm hlo hhi hp ha hb hmark
  have hsmall := marker_budget n r m hm hhi hbudget
  have hprefix : noninv p < tail.length := by
    omega
  let w : NoninvWord (n+1) (r+n) :=
    ⟨shift p ++ (s.length :: tail) ++ s,hP,hA,hN.trans (congrArg (·+n) hr)⟩
  refine ⟨w,?_⟩
  have hd := decode_legal_marker p s.length tail s hpM hpS hMS hmin hprefix
  rw [← hB,← he,ht] at hd
  exact hd

/-- The map may use classical choice, but its left inverse is a literal
    computable function on the word. -/
theorem noninv_strip_injection (n r m : Nat)
    (hm : 2 ≤ m) (hlo : m-1 ≤ n) (hhi : n ≤ tri m)
    (hbudget : m*(r+1) ≤ n+1) :
    ∃ f : NoninvWord n r → NoninvWord (n+1) (r+n),
      (∀ l, decodeStrip (m-1) (f l).val=l.val) ∧ Function.Injective f := by
  let f := fun l : NoninvWord n r =>
    Classical.choose (strip_replacement_exists n r m hm hlo hhi hbudget l)
  have hd : ∀ l, decodeStrip (m-1) (f l).val=l.val := by
    intro l
    exact Classical.choose_spec (strip_replacement_exists n r m hm hlo hhi hbudget l)
  refine ⟨f,hd,?_⟩
  intro l l' h
  apply Subtype.ext
  exact (hd l).symm.trans
    ((congrArg (fun w : NoninvWord (n+1) (r+n) => decodeStrip (m-1) w.val) h).trans (hd l'))

end OPL295
