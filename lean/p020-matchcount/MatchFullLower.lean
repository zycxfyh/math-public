import MatchFullBlock
namespace MatchingCount.FullPair
open RankTwo RankTwo.AnnZero

def compress {m : Nat} : Tree m → SmallTree m
  | .leaf x => .leaf (pairOf x)
  | .ask a b y n => if pairOf a=pairOf b then
        if a<b then compress y else compress n
      else .ask (pairOf a) (pairOf b) (compress y) (compress n)

def samePair {m : Nat} (c : Constraint m) : Bool := decide (pairOf c.1=pairOf c.2)

theorem compress_path {m : Nat} (q : Fin m → Fin m) (hq : Function.Injective q) (t : Tree m) :
    repEval q (compress t)=pairOf (eval (blockOrder q (fun _=>false)) t) ∧
    repCost q (compress t)+((trace (blockOrder q (fun _=>false)) t).filter samePair).length =
      actualCost (blockOrder q (fun _=>false)) t := by
  induction t with
  | leaf x => exact ⟨rfl,rfl⟩
  | ask a b y n iy inn =>
    by_cases h:pairOf a=pairOf b
    · have he:=block_same_false q a b h
      by_cases hab:a<b
      · have hp:=he.mpr hab
        simp [compress,h,hab,eval,hp,actualCost,trace,samePair,iy.1]
        omega
      · have hp : ¬ blockOrder q (fun _=>false) a < blockOrder q (fun _=>false) b := fun hh=>hab (he.mp hh)
        simp [compress,h,hab,eval,hp,actualCost,trace,samePair,inn.1]
        omega
    · have he:=block_cross q hq (fun _=>false) a b h
      by_cases hab:q (pairOf a)<q (pairOf b)
      · have hp:=he.mpr hab
        simp [compress,h,repEval,repCost,hab,eval,hp,actualCost,trace,samePair,iy.1]
        omega
      · have hp : ¬ blockOrder q (fun _=>false) a < blockOrder q (fun _=>false) b := fun hh=>hab (he.mp hh)
        simp [compress,h,repEval,repCost,hab,eval,hp,actualCost,trace,samePair,inn.1]
        omega

theorem compress_correct {m r : Nat} (hr : 0<r) (hm : r≤m) (t : Tree m)
    (hc : Correct (fullTarget hr hm) (some r) [] t) : RepCorrect hr hm (compress t) := by
  intro q hq
  rw [(compress_path q hq t).1]
  have he:=hc (blockOrder q (fun _=>false)) (block_legal hr hm q hq _) (by simp [Respects])
  have hv:=congrArg Fin.val he
  change 2*(q (pairOf (eval (blockOrder q (fun _=>false)) t))).val+side (fun _=>false) (eval (blockOrder q (fun _=>false)) t)=2*r-1 at hv
  have hs:=side_le (fun _=>false) (eval (blockOrder q (fun _=>false)) t)
  apply Fin.ext
  change (q (pairOf (eval (blockOrder q (fun _=>false)) t))).val=r-1
  omega

theorem must_internal {m r : Nat} (hr : 0<r) (hm : r≤m) (q : Fin m → Fin m)
    (hq : Function.Injective q) (t : Tree m) (hc : Correct (fullTarget hr hm) (some r) [] t) :
    0<((trace (blockOrder q (fun _=>false)) t).filter samePair).length := by
  let p:=blockOrder q (fun _=>false)
  let x:=eval p t
  let j:=pairOf x
  let p':=blockOrder q (fun i=>decide (i=j))
  have hout:=hc p (block_legal hr hm q hq _) (by simp [Respects])
  have hv:=congrArg Fin.val hout
  change 2*(q (pairOf x)).val+x.val%2=2*r-1 at hv
  have hb:x.val%2=1:=by omega
  have hqj:(q j).val=r-1:=by change (q (pairOf x)).val=r-1;omega
  by_contra hn
  have he : eval p' t=eval p t := by
    apply trace_agreement
    intro c hmem
    have hne : pairOf c.1≠pairOf c.2 := by
      intro he
      have h : c∈(trace p t).filter samePair:=List.mem_filter.mpr ⟨hmem,by simp [samePair,he]⟩
      have hh:=List.length_pos_of_mem h
      exact hn hh
    exact (block_cross q hq _ _ _ hne).trans (block_cross q hq _ _ _ hne).symm
  have hout':=hc p' (block_legal hr hm q hq _) (by simp [Respects])
  rw [he] at hout'
  have hv':=congrArg Fin.val hout'
  change 2*(q j).val+side (fun i=>decide (i=j)) x=2*r-1 at hv'
  have hz:side (fun i=>decide (i=j)) x=0:=by simp [side,j,hb]
  omega

theorem full_pair_lower_reduction {m r : Nat} (hr : 0<r) (hm : r≤m) (t : Tree m)
    (hc : Correct (fullTarget hr hm) (some r) [] t) :
    RepCorrect hr hm (compress t) ∧ ∀ q : Fin m → Fin m, Function.Injective q →
      repCost q (compress t)+1≤actualCost (blockOrder q (fun _=>false)) t := by
  refine ⟨compress_correct hr hm t hc,?_⟩
  intro q hq
  have h1:=(compress_path q hq t).2
  have h2:=must_internal hr hm q hq t hc
  omega
#print axioms full_pair_lower_reduction
end MatchingCount.FullPair
