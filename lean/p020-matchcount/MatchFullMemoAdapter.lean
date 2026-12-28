import MatchMemoTree
import MatchDistinctCharge
import AuditFullPair
namespace MatchingCount.FullPair
open RankTwo RankTwo.AnnZero
open MatchingCount.MemoTree hiding Tree

def localAnswer {m : Nat} (c : Constraint m) : Bool := decide (c.1<c.2)
def encodeCross {m : Nat} (c : Constraint m) : Option ((Fin m × Fin m) × Bool) :=
  if pairOf c.1=pairOf c.2 then none
  else if pairOf c.1<pairOf c.2 then some ((pairOf c.1,pairOf c.2),false)
  else some ((pairOf c.2,pairOf c.1),true)

def repOracle {m : Nat} (q : Fin m→Fin m) (e : Fin m × Fin m) : Bool :=
  decide (q e.1 < q e.2)

theorem sourceCross {m : Nat} (q : Fin m→Fin m) (hq : Function.Injective q)
    (c : Constraint m) :
    sourceOracle localAnswer encodeCross (repOracle q) c =
      decide (blockOrder q (fun _=>false) c.1 < blockOrder q (fun _=>false) c.2) := by
  by_cases h : pairOf c.1=pairOf c.2
  · simp [sourceOracle,encodeCross,h,localAnswer,block_same_false q _ _ h]
  · have hb := block_cross q hq (fun _=>false) c.1 c.2 h
    by_cases ho : pairOf c.1<pairOf c.2
    · simp [sourceOracle,encodeCross,h,ho,orient,repOracle,hb]
    · have hne : q (pairOf c.1) ≠ q (pairOf c.2) := fun he=>h (hq he)
      rcases lt_or_gt_of_ne hne with hlt|hgt
      · have hn : ¬ q (pairOf c.2)<q (pairOf c.1) := not_lt_of_ge (le_of_lt hlt)
        simp [sourceOracle,encodeCross,h,ho,orient,repOracle,hb,hlt,hn]
      · have hn : ¬ q (pairOf c.1)<q (pairOf c.2) := not_lt_of_ge (le_of_lt hgt)
        simp [sourceOracle,encodeCross,h,ho,orient,repOracle,hb,hgt,hn]

def fromOriginal {m : Nat} : MatchingCount.Tree m → MemoTree.Tree (Constraint m) (Fin m)
  | .leaf x => .leaf (pairOf x)
  | .ask a b y n => .query (a,b) (fromOriginal y) (fromOriginal n)

def toRepresentative {m : Nat} : MemoTree.Tree (Fin m × Fin m) (Fin m) → SmallTree m
  | .leaf x => .leaf x
  | .query e y n => .ask e.1 e.2 (toRepresentative y) (toRepresentative n)

theorem fromOriginal_run {m : Nat} (q : Fin m→Fin m) (hq : Function.Injective q)
    (t : MatchingCount.Tree m) :
    run (sourceOracle localAnswer encodeCross (repOracle q)) (fromOriginal t) =
      (pairOf (eval (blockOrder q (fun _=>false)) t),trace (blockOrder q (fun _=>false)) t) := by
  induction t with
  | leaf x => rfl
  | ask a b y n iy inn =>
    by_cases hab : blockOrder q (fun _=>false) a < blockOrder q (fun _=>false) b
    · simp [fromOriginal,run,sourceCross q hq (a,b),hab,iy,eval,trace]
    · simp [fromOriginal,run,sourceCross q hq (a,b),hab,inn,eval,trace]

theorem toRepresentative_run {m : Nat} (q : Fin m→Fin m)
    (t : MemoTree.Tree (Fin m × Fin m) (Fin m)) :
    (run (repOracle q) t).1 = repEval q (toRepresentative t) ∧
      (run (repOracle q) t).2.length = repCost q (toRepresentative t) := by
  induction t with
  | leaf x => exact ⟨rfl,rfl⟩
  | query e y n iy inn =>
    by_cases h : q e.1 < q e.2
    · simp [run,repOracle,h,toRepresentative,repEval,repCost,iy.1,iy.2]
    · simp [run,repOracle,h,toRepresentative,repEval,repCost,inn.1,inn.2]

def memoCompress {m : Nat} (t : MatchingCount.Tree m) : SmallTree m :=
  toRepresentative (compile localAnswer encodeCross (fromOriginal t) ∅ (fun _=>false))

theorem edgeKeys_eq {E : Type*} [DecidableEq E] (xs : List (Option E)) :
    edgeKeys xs = DistinctCharge.keys xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [edgeKeys,DistinctCharge.keys,ih]

theorem memoCompress_path {m : Nat} (q : Fin m→Fin m) (hq : Function.Injective q)
    (t : MatchingCount.Tree m) :
    repEval q (memoCompress t)=pairOf (eval (blockOrder q (fun _=>false)) t) ∧
    repCost q (memoCompress t)=
      (DistinctCharge.keys ((trace (blockOrder q (fun _=>false)) t).map
        (normalize encodeCross))).card := by
  have H := toRepresentative_run q (compile localAnswer encodeCross (fromOriginal t) ∅ (fun _=>false))
  have hV : Valid (repOracle q) ∅ (fun _=>false) := by intro e he; simpa using he
  rw [compile_run localAnswer encodeCross (repOracle q) (fromOriginal t) ∅ (fun _=>false) hV,
      fromOriginal_run q hq t] at H
  refine ⟨H.1.symm,?_⟩
  unfold memoCompress
  rw [← H.2, fresh_empty, edgeKeys_eq]

theorem memoCompress_correct {m r : Nat} (hr : 0<r) (hm : r≤m) (t : MatchingCount.Tree m)
    (hc : Correct (fullTarget hr hm) (some r) [] t) : RepCorrect hr hm (memoCompress t) := by
  intro q hq
  rw [(memoCompress_path q hq t).1]
  have he:=hc (blockOrder q (fun _=>false)) (block_legal hr hm q hq _) (by simp [Respects])
  have hv:=congrArg Fin.val he
  change 2*(q (pairOf (eval (blockOrder q (fun _=>false)) t))).val+side (fun _=>false) (eval (blockOrder q (fun _=>false)) t)=2*r-1 at hv
  have hs:=side_le (fun _=>false) (eval (blockOrder q (fun _=>false)) t)
  apply Fin.ext
  change (q (pairOf (eval (blockOrder q (fun _=>false)) t))).val=r-1
  omega
#print axioms memoCompress_path
#print axioms memoCompress_correct
end MatchingCount.FullPair

