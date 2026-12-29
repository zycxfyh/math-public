import IndependentGroupScreen
import Mathlib.Data.List.Sort
import Mathlib.Data.List.GetD
import Mathlib.Data.List.FinRange
namespace MatchingCount.SelectionLift
open RankTwo.AnnZero FullPair

def insertTree {n:Nat} (a:Fin n) : List (Fin n)→(List (Fin n)→SmallTree n)→SmallTree n
  | [],K => K [a]
  | b::bs,K => .ask b a (insertTree a bs (fun ys=>K (b::ys))) (K (a::b::bs))

def sortTree {n:Nat} : List (Fin n)→(List (Fin n)→SmallTree n)→SmallTree n
  | [],K => K []
  | a::xs,K => sortTree xs (fun ys=>insertTree a ys K)

theorem insertTree_eval {n:Nat} (p:Fin n→Fin n) (a:Fin n) (xs:List (Fin n))
    (K:List (Fin n)→SmallTree n) :
    repEval p (insertTree a xs K)=repEval p (K (xs.orderedInsert (fun x y=>p x≤p y) a)) := by
  induction xs generalizing K with
  | nil => rfl
  | cons b bs ih =>
    by_cases h:p b<p a
    · have hn:¬p a≤p b:=not_le_of_gt h
      simp [insertTree,repEval,h,List.orderedInsert_cons,hn,ih]
    · have hh:p a≤p b:=le_of_not_gt h
      simp [insertTree,repEval,h,List.orderedInsert_cons,hh]

theorem insertTree_cost {n:Nat} (p:Fin n→Fin n) (a:Fin n) (xs:List (Fin n))
    (K:List (Fin n)→SmallTree n) :
    repCost p (insertTree a xs K)≤xs.length+
      repCost p (K (xs.orderedInsert (fun x y=>p x≤p y) a)) := by
  induction xs generalizing K with
  | nil => simp [insertTree]
  | cons b bs ih =>
    by_cases h:p b<p a
    · have hn:¬p a≤p b:=not_le_of_gt h
      have H:=ih (fun ys=>K (b::ys))
      simp [insertTree,repCost,h,List.orderedInsert_cons,hn]
      omega
    · have hh:p a≤p b:=le_of_not_gt h
      simp [insertTree,repCost,h,List.orderedInsert_cons,hh]

theorem sortTree_eval {n:Nat} (p:Fin n→Fin n) (xs:List (Fin n))
    (K:List (Fin n)→SmallTree n) :
    repEval p (sortTree xs K)=repEval p (K (xs.insertionSort (fun x y=>p x≤p y))) := by
  induction xs generalizing K with
  | nil => rfl
  | cons a xs ih => simp [sortTree,ih,insertTree_eval]

def tri : Nat→Nat
  | 0 => 0
  | n+1 => tri n+n

theorem sortTree_cost {n:Nat} (p:Fin n→Fin n) (xs:List (Fin n))
    (K:List (Fin n)→SmallTree n) :
    repCost p (sortTree xs K)≤tri xs.length+
      repCost p (K (xs.insertionSort (fun x y=>p x≤p y))) := by
  induction xs generalizing K with
  | nil => simp [sortTree,tri]
  | cons a xs ih =>
    have H:=ih (fun ys=>insertTree a ys K)
    have HH:=insertTree_cost p a (xs.insertionSort (fun x y=>p x≤p y)) K
    simp only [List.length_insertionSort] at HH
    simp only [sortTree,List.length_cons,tri,List.insertionSort_cons]
    omega

theorem tri_twice (n:Nat) : 2*tri n=n*(n-1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero => rfl
    | succ n =>
      simp only [tri,Nat.add_sub_cancel] at ih ⊢
      nlinarith

theorem tri_small (n:Nat) (hn:n≤120) : tri n≤60*n := by
  have H:=tri_twice n
  have HH:=Nat.mul_le_mul_left n (show n-1≤120 by omega)
  rw [Nat.mul_comm n 120] at HH
  omega

theorem sortedRanks_eq {n:Nat} (p:Fin n→Fin n) (hp:Function.Injective p) :
    ((List.finRange n).insertionSort (fun x y=>p x≤p y)).map p=List.finRange n := by
  let e:Fin n≃Fin n:=Equiv.ofBijective p ⟨hp,Finite.surjective_of_injective hp⟩
  have hperm:List.Perm ((List.finRange n).map p) (List.finRange n):=Equiv.Perm.map_finRange_perm e
  rw [List.map_insertionSort (fun x y=>p x≤p y) (fun (x y:Fin n)=>x≤y) p _ (by intro a ha b hb;rfl)]
  have H:List.Perm (((List.finRange n).map p).insertionSort (fun x y=>x≤y)) (List.finRange n) :=
    (List.perm_insertionSort _ _).trans hperm
  exact H.eq_of_sortedLE (List.sortedLE_insertionSort (l:=(List.finRange n).map p)) (List.sortedLT_finRange n).sortedLE

def sortingSelect {n k:Nat} (z:Fin n) : SmallTree n :=
  sortTree (List.finRange n) (fun xs=>.leaf (xs.getD (k-1) z))

theorem sortingSelect_correct {n k:Nat} (hr:0<k) (hm:k≤n) (z:Fin n) :
    RepCorrect hr hm (sortingSelect (k:=k) z) := by
  intro p hp
  unfold sortingSelect
  rw [sortTree_eval]
  change p (((List.finRange n).insertionSort (fun x y=>p x≤p y)).getD (k-1) z)=repTarget hr hm
  rw [←List.getD_map _ z p,sortedRanks_eq p hp]
  simp [List.getD_eq_getElem?_getD,repTarget,show k-1<n by omega]

theorem sortingSelect_cost {n k:Nat} (p:Fin n→Fin n) (z:Fin n) :
    repCost p (sortingSelect (k:=k) z)≤tri n := by
  have H:=sortTree_cost p (List.finRange n) (fun xs=>.leaf (xs.getD (k-1) z))
  simpa [sortingSelect,repCost] using H

theorem small_select {n k:Nat} (hr:0<k) (hm:k≤n) (hn:n≤120) :
    SelectBound n k (60*n) := by
  let z:Fin n:=⟨0,by omega⟩
  exact ⟨hr,hm,sortingSelect (k:=k) z,sortingSelect_correct hr hm z,
    fun p hp=>(sortingSelect_cost p z).trans (tri_small n hn)⟩

#print axioms sortingSelect_correct
#print axioms sortingSelect_cost
#print axioms small_select
end MatchingCount.SelectionLift

