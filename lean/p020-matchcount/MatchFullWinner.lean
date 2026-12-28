import MatchFullMemoAdapter
import MatchDemoteGeometry
import MatchFullSemantic
namespace MatchingCount.FullPair
open RankTwo RankTwo.AnnZero DemoteGeometry
open MemoTree hiding Tree

def internalAt {m : Nat} (j : Fin m) (c : Constraint m) : Prop :=
  pairOf c.1=j ∧ pairOf c.2=j ∧ c.1≠c.2

theorem must_winner_internal {m r : Nat} (hr : 0<r) (hm : r≤m)
    (q : Fin m→Fin m) (hq : Function.Injective q) (t : MatchingCount.Tree m)
    (hc : Correct (fullTarget hr hm) (some r) [] t) :
    ∃ c ∈ trace (blockOrder q (fun _=>false)) t,
      internalAt (pairOf (eval (blockOrder q (fun _=>false)) t)) c := by
  let p:=blockOrder q (fun _=>false)
  let x:=eval p t
  let j:=pairOf x
  let p':=blockOrder q (fun i=>decide (i=j))
  have hout:=hc p (block_legal hr hm q hq _) (by simp [Respects])
  have hv:=congrArg Fin.val hout
  change 2*(q (pairOf x)).val+x.val%2=2*r-1 at hv
  have hb:x.val%2=1:=by omega
  by_contra hn
  have he : eval p' t=eval p t := by
    apply trace_agreement
    intro c hmem
    by_cases hsame : pairOf c.1=pairOf c.2
    · by_cases hj : pairOf c.1=j
      · have hEq : c.1=c.2 := by
          by_contra hne
          exact hn ⟨c,hmem,hj,hsame.symm.trans hj,hne⟩
        simp [hEq]
      · have hj' : pairOf c.2≠j := by simpa [← hsame] using hj
        change blockOrder q (fun _=>false) c.1 < blockOrder q (fun _=>false) c.2 ↔
          blockOrder q (fun i=>decide (i=j)) c.1 < blockOrder q (fun i=>decide (i=j)) c.2
        simp [blockOrder,side,hj,hj']
    · exact (block_cross q hq _ _ _ hsame).trans (block_cross q hq _ _ _ hsame).symm
  have hout':=hc p' (block_legal hr hm q hq _) (by simp [Respects])
  rw [he] at hout'
  have hv':=congrArg Fin.val hout'
  change 2*(q j).val+side (fun i=>decide (i=j)) x=2*r-1 at hv'
  have hz:side (fun i=>decide (i=j)) x=0:=by simp [side,j,hb]
  omega

theorem count_map_two {A B : Type*} [DecidableEq B] (f : A→B) (xs : List A)
    {a b : A} (ha : a∈xs) (hb : b∈xs) (hne : a≠b)
    (he : f a=f b) : 2 ≤ (xs.map f).count (f a) := by
  induction xs with
  | nil => contradiction
  | cons c xs ih =>
    rcases List.mem_cons.mp ha with hac|hat
    · subst c
      have hbt : b∈xs := (List.mem_cons.mp hb).resolve_left (Ne.symm hne)
      have hmem : f a∈xs.map f := List.mem_map.mpr ⟨b,hbt,he.symm⟩
      have hp := List.count_pos_iff.mpr hmem
      have hh : ((a::xs).map f).count (f a) = (xs.map f).count (f a)+1 := by simp [List.count_cons]
      rw [hh]
      omega
    · rcases List.mem_cons.mp hb with hbc|hbt
      · subst c
        have hmem : f a∈xs.map f := List.mem_map.mpr ⟨a,hat,rfl⟩
        have hp := List.count_pos_iff.mpr hmem
        have hh : ((b::xs).map f).count (f a) = (xs.map f).count (f a)+1 := by simp [List.count_cons,he]
        rw [hh]
        omega
      · have H:=ih hat hbt
        simp [List.count_cons]
        split <;> omega

#print axioms must_winner_internal
#print axioms count_map_two
end MatchingCount.FullPair

