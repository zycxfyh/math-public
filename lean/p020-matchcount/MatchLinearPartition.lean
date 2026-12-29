import IndependentGroupScreen
namespace MatchingCount.SelectionLift
open RankTwo.AnnZero FullPair

def partitionData {n:Nat} (p:Fin n→Fin n) (w:Fin n) :
    List (Fin n)→Finset (Fin n)×Finset (Fin n)
  | [] => (∅,∅)
  | a::xs =>
      let (L,R):=partitionData p w xs
      if p a<p w then (insert a L,R) else (L,insert a R)

def partitionTree {n:Nat} (w:Fin n) :
    List (Fin n)→(Finset (Fin n)×Finset (Fin n)→SmallTree n)→SmallTree n
  | [],K => K (∅,∅)
  | a::xs,K => .ask a w
      (partitionTree w xs (fun v=>K (insert a v.1,v.2)))
      (partitionTree w xs (fun v=>K (v.1,insert a v.2)))

theorem partition_eval {n:Nat} (p:Fin n→Fin n) (w:Fin n) (xs:List (Fin n))
    (K:Finset (Fin n)×Finset (Fin n)→SmallTree n) :
    repEval p (partitionTree w xs K)=repEval p (K (partitionData p w xs)) := by
  induction xs generalizing K with
  | nil => rfl
  | cons a xs ih =>
    by_cases h:p a<p w <;> simp [partitionTree,repEval,partitionData,h,ih]

theorem partition_cost {n:Nat} (p:Fin n→Fin n) (w:Fin n) (xs:List (Fin n))
    (K:Finset (Fin n)×Finset (Fin n)→SmallTree n) :
    repCost p (partitionTree w xs K)=xs.length+repCost p (K (partitionData p w xs)) := by
  induction xs generalizing K with
  | nil => simp [partitionTree,partitionData]
  | cons a xs ih =>
    by_cases h:p a<p w <;> simp [partitionTree,repCost,partitionData,h,ih] <;> omega

theorem partition_data_spec {n:Nat} (p:Fin n→Fin n) (w:Fin n) (xs:List (Fin n)) :
    (partitionData p w xs).1=xs.toFinset.filter (fun x=>p x<p w) ∧
    (partitionData p w xs).2=xs.toFinset.filter (fun x=>¬p x<p w) := by
  induction xs with
  | nil => simp [partitionData]
  | cons a xs ih =>
    by_cases h:p a<p w
    · simp [partitionData,h,ih.1,ih.2,Finset.filter_insert]
    · simp [partitionData,h,ih.1,ih.2,Finset.filter_insert]

def restList {n:Nat} (w:Fin n) : List (Fin n) := listed (Finset.univ.erase w)
def lowSet {n:Nat} (p:Fin n→Fin n) (w:Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun x=>p x<p w
def highSet {n:Nat} (p:Fin n→Fin n) (w:Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun x=>p w<p x

theorem restList_length {n:Nat} (w:Fin n) : (restList w).length=n-1 := by
  rw [restList,listed_length,Finset.card_erase_of_mem (Finset.mem_univ w)]
  simp

theorem partition_rest {n:Nat} (p:Fin n→Fin n) (hp:Function.Injective p) (w:Fin n) :
    partitionData p w (restList w)=(lowSet p w,highSet p w) := by
  have hs:(restList w).toFinset=Finset.univ.erase w:=by
    ext x
    simp [restList,listed_mem]
  have H:=partition_data_spec p w (restList w)
  rw [hs] at H
  apply Prod.ext
  · rw [H.1]
    ext x
    simp only [lowSet,Finset.mem_filter,Finset.mem_erase,Finset.mem_univ,true_and,and_true]
    exact ⟨fun h=>h.2,fun h=>⟨fun he=>by subst x;exact (lt_irrefl _) h,h⟩⟩
  · rw [H.2]
    ext x
    simp only [highSet,Finset.mem_filter,Finset.mem_erase,Finset.mem_univ,true_and,and_true]
    constructor
    · intro H
      exact lt_of_le_of_ne (le_of_not_gt H.2) (fun he=>H.1 (hp he.symm))
    · intro H
      exact ⟨fun he=>by subst x;exact (lt_irrefl _) H,not_lt_of_ge (le_of_lt H)⟩

theorem low_card {n:Nat} (p:Fin n→Fin n) (hp:Function.Injective p) (w:Fin n) :
    (lowSet p w).card=(p w).val := before_card p hp w

#print axioms partition_eval
#print axioms partition_cost
#print axioms partition_rest
end MatchingCount.SelectionLift

