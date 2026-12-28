import IndependentExactOrderedAudit
namespace MatchingCount.RankTwo.AnnZero.ExactCandidate

def liftOrdinary {m : Nat} : SmallTree (2*m) → Tree m
  | .leaf j => .leaf j
  | .ask a b y n => .ask a b (liftOrdinary y) (liftOrdinary n)

def widenOrder {m : Nat} (p : Order m) (x : Fin (2*m)) : Key (2*m) :=
  ⟨(p x).val,by have h:=(p x).isLt;omega⟩

theorem liftOrdinary_height {m : Nat} (t : SmallTree (2*m)) : height (liftOrdinary t)=smallHeight t := by
  induction t <;> simp_all [liftOrdinary,height,smallHeight]

theorem liftOrdinary_eval {m : Nat} (p : Order m) (t : SmallTree (2*m)) :
    eval p (liftOrdinary t)=smallEval (widenOrder p) t := by
  induction t with
  | leaf x => rfl
  | ask a b y n iy inn =>
    have he : widenOrder p a<widenOrder p b ↔ p a<p b := Iff.rfl
    by_cases h:p a<p b <;> simp [liftOrdinary,eval,smallEval,he,h,iy,inn]

theorem ordinary_upper {m L : Nat} (hm : 2≤m) (hcap : 2*m≤2^L) :
    ∃ t : Tree m, height t≤2*m+L-2 ∧ Correct (target (by omega : 0<m)) none [] t := by
  let t:=tournamentSecond (by omega : 2≤2*m) L
  refine ⟨liftOrdinary t,?_,?_⟩
  · have h:=tournament_second_height (by omega : 2≤2*m) L hcap
    have hL:0<L := by
      by_contra hn
      have he:L=0:=by omega
      rw [he] at hcap
      simp at hcap
      omega
    rw [liftOrdinary_height]
    change smallHeight (tournamentSecond (by omega : 2≤2*m) L)≤_
    omega
  · intro p hp _
    have hi:Function.Injective (widenOrder p) := fun a b h=>hp.1 (Fin.ext (congrArg (fun x : Key (2*m) => x.val) h))
    obtain ⟨a,ha⟩:=(Finite.surjective_of_injective hp.1) (key0 hm)
    obtain ⟨b,hb⟩:=(Finite.surjective_of_injective hp.1) (target (by omega : 0<m))
    have ha':widenOrder p a=key0 (by omega : 2≤2*m):=Fin.ext (congrArg (fun x : Key m => x.val) ha)
    have hb':widenOrder p b=target (by omega : 0<2*m):=Fin.ext (congrArg (fun x : Key m => x.val) hb)
    have h:=tournament_second_correct (by omega : 2≤2*m) L hcap (widenOrder p) hi ⟨a,ha'⟩ ⟨b,hb'⟩
    rw [liftOrdinary_eval]
    exact Fin.ext (congrArg (fun x : Key (2*m) => x.val) h)
#print axioms ordinary_upper
end MatchingCount.RankTwo.AnnZero.ExactCandidate
