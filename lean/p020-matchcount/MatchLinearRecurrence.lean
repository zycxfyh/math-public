import MatchPivotBounds
namespace MatchingCount.SelectionLift
open RankTwo.AnnZero FullPair

theorem high_card {n:Nat} (p:Fin n→Fin n) (hp:Function.Injective p) (w:Fin n) :
    (highSet p w).card=n-1-(p w).val := by
  have H:highSet p w=Finset.univ \ insert w (lowSet p w) := by
    ext x
    simp only [highSet,lowSet,Finset.mem_filter,Finset.mem_univ,true_and,
      Finset.mem_sdiff,Finset.mem_insert,not_or]
    constructor
    · intro h
      exact ⟨fun he=>by subst x;exact (lt_irrefl _) h,not_lt_of_ge (le_of_lt h)⟩
    · intro h
      exact lt_of_le_of_ne (le_of_not_gt h.2) (fun he=>h.1 (hp he.symm))
  have hn:w∉lowSet p w:=by simp [lowSet]
  rw [H,Finset.card_sdiff]
  simp [Finset.card_insert_of_notMem hn,low_card p hp]
  omega

def reverseRank {n:Nat} (x:Fin n) : Fin n :=
  ⟨n-1-x.val,by have h:=x.isLt;omega⟩

theorem reverseRank_twice {n:Nat} (x:Fin n) : reverseRank (reverseRank x)=x := by
  apply Fin.ext
  change n-1-(n-1-x.val)=x.val
  have h:=x.isLt
  omega

theorem reverseRank_inj {n:Nat} : Function.Injective (@reverseRank n) := by
  intro a b h
  simpa only [reverseRank_twice] using congrArg reverseRank h

theorem reverseRank_lt {n:Nat} (a b:Fin n) : reverseRank a<reverseRank b ↔ b<a := by
  change n-1-a.val<n-1-b.val ↔ b.val<a.val
  have ha:=a.isLt
  have hb:=b.isLt
  omega

def reverseSmall {n:Nat} : SmallTree n→SmallTree n
  | .leaf a => .leaf a
  | .ask a b y no => .ask b a (reverseSmall y) (reverseSmall no)

theorem reverseSmall_eval {n:Nat} (p:Fin n→Fin n) (t:SmallTree n) :
    repEval p (reverseSmall t)=repEval (reverseRank∘p) t := by
  induction t with
  | leaf a => rfl
  | ask a b y no iy ino =>
    by_cases h:p b<p a <;> simp [reverseSmall,repEval,Function.comp_def,reverseRank_lt,h,iy,ino]

theorem reverseSmall_cost {n:Nat} (p:Fin n→Fin n) (t:SmallTree n) :
    repCost p (reverseSmall t)=repCost (reverseRank∘p) t := by
  induction t with
  | leaf a => rfl
  | ask a b y no iy ino =>
    by_cases h:p b<p a <;> simp [reverseSmall,repCost,Function.comp_def,reverseRank_lt,h,iy,ino]

theorem lower_contained {n k:Nat} (p:Fin n→Fin n) (w:Fin n) (h:k≤(p w).val) :
    ∀ x,(p x).val<k→x∈lowSet p w := by
  intro x hx
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by change (p x).val < (p w).val; omega⟩

theorem upper_contained {n k:Nat} (p:Fin n→Fin n) (w:Fin n) (hm:k≤n) (h:(p w).val+1<k) :
    ∀ x,((reverseRank∘p) x).val<n-k+1→x∈highSet p w := by
  intro x hx
  change n-1-(p x).val<n-k+1 at hx
  have hv:=(p x).isLt
  have hw:=(p w).isLt
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by change (p w).val<(p x).val;omega⟩

theorem balanced_branches {n v:Nat} (hv:v<n)
    (hlo:3*((n/5+1)/2)≤v+1) (hhi:3*(n/5-(n/5+1)/2+1)≤n-v) :
    10*v≤7*n+12 ∧ 10*(n-1-v)≤7*n+12 := by omega

theorem induction_budget {n s:Nat} (hn:120<n) (hs:10*s≤7*n+12) :
    10*(n/5)+100*(n/5)+(n-1)+100*s≤100*n := by omega

#print axioms high_card
#print axioms reverseSmall_eval
#print axioms upper_contained
#print axioms balanced_branches
#print axioms induction_budget
end MatchingCount.SelectionLift

