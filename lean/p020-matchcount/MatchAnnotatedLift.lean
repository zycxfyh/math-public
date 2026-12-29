import MatchSubsetLift
namespace MatchingCount.SelectionLift
open RankTwo.AnnZero FullPair

def widenRank {s:Nat} (q:Fin s→Fin s) (x:Fin s) : Key s :=
  ⟨(q x).val,by have h:=(q x).isLt;omega⟩

theorem widen_inj {s:Nat} (q:Fin s→Fin s) (hq:Function.Injective q) :
    Function.Injective (widenRank q) := fun a b h=>hq (Fin.ext (congrArg (fun x:Key s=>x.val) h))

theorem rankOrder_fixed {s:Nat} (q:Fin s→Fin s) (hq:Function.Injective q) :
    rankOrder (fun x=>(q x).val)=q := by
  funext x
  apply Fin.ext
  exact before_card q hq x

def partLift {s n:Nat} (e:Fin s↪Fin n)
    (K:(Fin s × Finset (Fin s))→SmallTree n) : PartTree s→SmallTree n
  | .leaf w S => K (w,S)
  | .ask a b y f => .ask (e a) (e b) (partLift e K y) (partLift e K f)

theorem partLift_eval {s n:Nat} (p:Fin n→Fin n) (e:Fin s↪Fin n)
    (K:(Fin s × Finset (Fin s))→SmallTree n) (t:PartTree s) :
    repEval p (partLift e K t)=repEval p (K (partEval (widenRank (restricted p e)) t)) := by
  induction t with
  | leaf w S => rfl
  | ask a b y f iy inn =>
    have H:widenRank (restricted p e) a<widenRank (restricted p e) b ↔ p (e a)<p (e b):=
      restricted_lt p e a b
    by_cases h:p (e a)<p (e b)
    · have hq:=H.mpr h
      simp [partLift,repEval,partEval,h,hq,iy]
    · have hq:¬widenRank (restricted p e) a<widenRank (restricted p e) b:=fun hh=>h (H.mp hh)
      simp [partLift,repEval,partEval,h,hq,inn]

theorem partLift_cost {s n:Nat} (p:Fin n→Fin n) (e:Fin s↪Fin n)
    (K:(Fin s × Finset (Fin s))→SmallTree n) (t:PartTree s) :
    repCost p (partLift e K t)=partCost (widenRank (restricted p e)) t+
      repCost p (K (partEval (widenRank (restricted p e)) t)) := by
  induction t with
  | leaf w S => simp [partLift,partEval,partCost]
  | ask a b y f iy inn =>
    have H:widenRank (restricted p e) a<widenRank (restricted p e) b ↔ p (e a)<p (e b):=
      restricted_lt p e a b
    by_cases h:p (e a)<p (e b)
    · have hq:=H.mpr h
      simp [partLift,repCost,partEval,partCost,h,hq,iy]
      omega
    · have hq:¬widenRank (restricted p e) a<widenRank (restricted p e) b:=fun hh=>h (H.mp hh)
      simp [partLift,repCost,partEval,partCost,h,hq,inn]
      omega

theorem selected_groups {s n r:Nat} (hr:0<r) (hm:r≤s) (t:SmallTree s)
    (hc:RepCorrect hr hm t) (C:Nat)
    (hcost:∀ q:Fin s→Fin s, Function.Injective q → repCost q t≤C)
    (p:Fin n→Fin n) (e:Fin s↪Fin n) (hp:Function.Injective p) :
    let v:=partEval (widenRank (restricted p e)) (annotate [] t)
    v.2.card=r ∧ v.1∈v.2 ∧ (∀ j∈v.2,p (e j)≤p (e v.1)) ∧
      (∀ j∉v.2,p (e v.1)<p (e j)) ∧
      partCost (widenRank (restricted p e)) (annotate [] t)≤C := by
  let q:=restricted p e
  have hqi:=restricted_inj p e hp
  have H:=annotate_correct hr hm t hc (widenRank q) (widen_inj q hqi)
  let v:=partEval (widenRank q) (annotate [] t)
  change v.2.card=r ∧ v.1∈v.2 ∧ (∀ j∈v.2,widenRank q j≤widenRank q v.1) ∧
    (∀ j∉v.2,widenRank q v.1<widenRank q j) at H
  change v.2.card=r ∧ v.1∈v.2 ∧ (∀ j∈v.2,p (e j)≤p (e v.1)) ∧
    (∀ j∉v.2,p (e v.1)<p (e j)) ∧ partCost (widenRank q) (annotate [] t)≤C
  refine ⟨H.1,H.2.1,?_,?_,?_⟩
  · intro j hj
    have Hle:=H.2.2.1 j hj
    by_contra hbad
    have hg:p (e v.1)<p (e j):=lt_of_not_ge hbad
    have hq:= (restricted_lt p e v.1 j).mpr hg
    exact (not_lt_of_ge Hle) hq
  · intro j hj
    exact (restricted_lt p e v.1 j).mp (H.2.2.2 j hj)
  · rw [annotate_cost]
    change repCost (rankOrder (fun j=>(q j).val)) t≤C
    rw [rankOrder_fixed q hqi]
    exact hcost q hqi

#print axioms partLift_eval
#print axioms partLift_cost
#print axioms selected_groups
end MatchingCount.SelectionLift

