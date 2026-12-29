import IndependentReversal
namespace MatchingCount.SelectionLift
open RankTwo.AnnZero FullPair

def restricted {s n:Nat} (p:Fin n→Fin n) (e:Fin s↪Fin n) : Fin s→Fin s :=
  rankOrder (fun x=>(p (e x)).val)

theorem restricted_lt {s n:Nat} (p:Fin n→Fin n) (e:Fin s↪Fin n) (a b:Fin s) :
    restricted p e a < restricted p e b ↔ p (e a)<p (e b) :=
  rankOrder_lt _ _ _

theorem restricted_inj {s n:Nat} (p:Fin n→Fin n) (e:Fin s↪Fin n)
    (hp:Function.Injective p) : Function.Injective (restricted p e) :=
  rankOrder_inj _ (fun a b h=>e.injective (hp (Fin.ext h)))

def liftSmall {s n:Nat} (e:Fin s↪Fin n) : SmallTree s→SmallTree n
  | .leaf x => .leaf (e x)
  | .ask a b y f => .ask (e a) (e b) (liftSmall e y) (liftSmall e f)

theorem liftSmall_eval {s n:Nat} (p:Fin n→Fin n) (e:Fin s↪Fin n) (t:SmallTree s) :
    repEval p (liftSmall e t)=e (repEval (restricted p e) t) := by
  induction t with
  | leaf x => rfl
  | ask a b y f iy iff =>
    by_cases h:p (e a)<p (e b)
    · have H:restricted p e a<restricted p e b:=(restricted_lt p e a b).mpr h
      simp [liftSmall,repEval,h,H,iy]
    · have H:¬restricted p e a<restricted p e b:=fun hh=>h ((restricted_lt p e a b).mp hh)
      simp [liftSmall,repEval,h,H,iff]

theorem liftSmall_cost {s n:Nat} (p:Fin n→Fin n) (e:Fin s↪Fin n) (t:SmallTree s) :
    repCost p (liftSmall e t)=repCost (restricted p e) t := by
  induction t with
  | leaf x => rfl
  | ask a b y f iy iff =>
    by_cases h:p (e a)<p (e b)
    · have H:restricted p e a<restricted p e b:=(restricted_lt p e a b).mpr h
      simp [liftSmall,repCost,h,H,iy]
    · have H:¬restricted p e a<restricted p e b:=fun hh=>h ((restricted_lt p e a b).mp hh)
      simp [liftSmall,repCost,h,H,iff]

def bindSmall {n:Nat} (K:Fin n→SmallTree n) : SmallTree n→SmallTree n
  | .leaf x => K x
  | .ask a b y f => .ask a b (bindSmall K y) (bindSmall K f)

theorem bindSmall_eval {n:Nat} (p:Fin n→Fin n) (K:Fin n→SmallTree n) (t:SmallTree n) :
    repEval p (bindSmall K t)=repEval p (K (repEval p t)) := by
  induction t with
  | leaf x => rfl
  | ask a b y f iy iff => by_cases h:p a<p b <;> simp [bindSmall,repEval,h,iy,iff]

theorem bindSmall_cost {n:Nat} (p:Fin n→Fin n) (K:Fin n→SmallTree n) (t:SmallTree n) :
    repCost p (bindSmall K t)=repCost p t+repCost p (K (repEval p t)) := by
  induction t with
  | leaf x => simp [bindSmall,repCost,repEval]
  | ask a b y f iy iff => by_cases h:p a<p b <;> simp [bindSmall,repCost,repEval,h,iy,iff] <;> omega

theorem lift_rank_correct {s n r:Nat} (hr:0<r) (hm:r≤s)
    (t:SmallTree s) (hc:RepCorrect hr hm t) (C:Nat)
    (hcost:∀ q:Fin s→Fin s, Function.Injective q → repCost q t ≤ C)
    (p:Fin n→Fin n) (e:Fin s↪Fin n) (hp:Function.Injective p) :
    (∃ x:Fin s, e x=repEval p (liftSmall e t) ∧ restricted p e x=repTarget hr hm) ∧
      repCost p (liftSmall e t)≤C := by
  refine ⟨⟨repEval (restricted p e) t,(liftSmall_eval p e t).symm,hc _ (restricted_inj p e hp)⟩,?_⟩
  rw [liftSmall_cost]
  exact hcost _ (restricted_inj p e hp)

def reverseEmbedding : Fin 2↪Fin 4 :=
  ⟨fun x=>⟨3-2*x.val,by omega⟩,fun a b h=>Fin.ext (by
    have H:=congrArg Fin.val h
    change 3-2*a.val=3-2*b.val at H
    have ha:=a.isLt
    have hb:=b.isLt
    omega)⟩

def twoMin : SmallTree 2 := .ask 0 1 (.leaf 0) (.leaf 1)

theorem reverse_embedding_control :
    repEval (fun x:Fin 4=>x) (liftSmall reverseEmbedding twoMin)=1 ∧
    repCost (fun x:Fin 4=>x) (liftSmall reverseEmbedding twoMin)=1 := by decide

theorem hidden_index_negative :
    reverseEmbedding (repEval (fun x:Fin 2=>x) twoMin) ≠
      repEval (fun x:Fin 4=>x) (liftSmall reverseEmbedding twoMin) := by decide

#print axioms restricted_inj
#print axioms liftSmall_eval
#print axioms liftSmall_cost
#print axioms bindSmall_eval
#print axioms bindSmall_cost
#print axioms lift_rank_correct
#print axioms reverse_embedding_control
#print axioms hidden_index_negative
end MatchingCount.SelectionLift

