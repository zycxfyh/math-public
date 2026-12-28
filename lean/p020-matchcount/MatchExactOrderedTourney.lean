import MatchExactOrderedCore
namespace MatchingCount.RankTwo.AnnZero.ExactCandidate

def tagFirst {m : Nat} (w : Fin m) : SmallTree m → SmallOrdered m
  | .leaf v => .leaf w v
  | .ask a b y n => .ask a b (tagFirst w y) (tagFirst w n)

theorem tag_second {m : Nat} (w : Fin m) (t : SmallTree m) :
    smallProject false (tagFirst w t)=t := by induction t <;> simp_all [tagFirst,smallProject]

theorem tag_first {m : Nat} (p : Fin m → Key m) (w : Fin m) (t : SmallTree m) :
    (orderedSmallEval p (tagFirst w t)).1=w := by
  induction t with
  | leaf v => rfl
  | ask a b y n iy inn => by_cases h:p a<p b <;> simp [tagFirst,orderedSmallEval,h,iy,inn]

def orderedTourney {m : Nat} (z : Fin m) : Nat → List (Fin m) → (WinnerRecord m → SmallOrdered m) → SmallOrdered m
  | 0,xs,K => K (xs.headD z,[])
  | d+1,xs,K => if xs.length≤1 then K (xs.headD z,[]) else
    orderedTourney z d (leftHalf xs) (fun a =>
      orderedTourney z d (rightHalf xs) (fun b =>
        .ask a.1 b.1 (K (a.1,b.1::a.2)) (K (b.1,a.1::b.2))))

theorem ordered_tourney_projection {m : Nat} (z : Fin m) (d : Nat) (xs : List (Fin m))
    (K : WinnerRecord m → SmallOrdered m) (first : Bool) :
    smallProject first (orderedTourney z d xs K)=tourneyTree z d xs (fun w=>smallProject first (K w)) := by
  induction d generalizing xs K with
  | zero => rfl
  | succ d ih =>
    by_cases h:xs.length≤1
    · simp [orderedTourney,tourneyTree,h]
    · simp only [orderedTourney,tourneyTree,h,ite_false]
      rw [ih]
      congr 1
      funext a
      rw [ih]
      rfl

def orderedSecond {m : Nat} (hm : 2≤m) (d : Nat) : SmallOrdered m :=
  orderedTourney (zeroPair (by omega)) d (List.finRange m) (fun w => tagFirst w.1 (secondFinish w))

theorem ordered_second_projection {m : Nat} (hm : 2≤m) (d : Nat) :
    smallProject false (orderedSecond hm d)=tournamentSecond hm d := by
  unfold orderedSecond tournamentSecond
  rw [ordered_tourney_projection]
  congr 1
  funext w
  exact tag_second _ _

theorem ordered_second_correct {m : Nat} (hm : 2≤m) (d : Nat) (hcap : m≤2^d) :
    SmallOrderedCorrect hm (orderedSecond hm d) := by
  intro p hi h0 h1
  constructor
  · obtain ⟨a,ha⟩:=h0
    let z:=zeroPair (by omega : 0<m)
    let xs:=List.finRange m
    let w:=tourneyData p z d xs
    have hw : TournamentEvidence p xs w := tourney_evidence p hi z d xs (by exact List.nodup_finRange m) (by simp [xs]; omega) (by simpa [xs] using hcap)
    have hm0:=hw.2.1 a (by simp [xs])
    rw [ha] at hm0
    have hzero : (p w.1).val=0 := by change (p w.1).val≤0 at hm0; omega
    have he : (orderedSmallEval p (orderedSecond hm d)).1=w.1 := by
      have he := project_eval p (orderedSecond hm d) true
      simp only [if_true] at he
      rw [← he]
      change smallEval p (smallProject true (orderedTourney z d xs (fun w=>tagFirst w.1 (secondFinish w))))=w.1
      rw [ordered_tourney_projection,tourney_eval]
      change smallEval p (smallProject true (tagFirst w.1 (secondFinish w)))=w.1
      rw [project_eval]
      exact tag_first _ _ _
    rw [he,hzero]
  · have h:=tournament_second_correct hm d hcap p hi h0 h1
    rw [← ordered_second_projection hm d,project_eval] at h
    exact h

theorem ordered_second_height {m : Nat} (hm : 2≤m) (d : Nat) (hcap : m≤2^d) :
    smallHeight (smallProject false (orderedSecond hm d))≤m-1+(d-1) := by
  rw [ordered_second_projection]; exact tournament_second_height hm d hcap
#print axioms ordered_second_correct
end MatchingCount.RankTwo.AnnZero.ExactCandidate
