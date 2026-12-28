import MatchExactZeroContest
namespace MatchingCount.RankTwo.AnnZero.ExactCandidate

-- Construction of a balanced tournament as an actual comparison tree with
-- continuation carrying the winner and the directly defeated opponents.
-- The empty/default branch is unreachable under the nonempty capacity
-- invariant and creates no comparison with a fake sentinel.
abbrev WinnerRecord (m : Nat) := Fin m × List (Fin m)

def leftHalf {m : Nat} (xs : List (Fin m)) : List (Fin m) := xs.take ((xs.length+1)/2)
def rightHalf {m : Nat} (xs : List (Fin m)) : List (Fin m) := xs.drop ((xs.length+1)/2)

def winRecord {m : Nat} (p : Fin m→Key m) (a b : WinnerRecord m) : WinnerRecord m :=
  if p a.1<p b.1 then (a.1,b.1::a.2) else (b.1,a.1::b.2)

def tourneyData {m : Nat} (p : Fin m→Key m) (z : Fin m) : Nat→List (Fin m)→WinnerRecord m
  | 0,xs => (xs.headD z,[])
  | d+1,xs => if xs.length≤1 then (xs.headD z,[]) else
      winRecord p (tourneyData p z d (leftHalf xs)) (tourneyData p z d (rightHalf xs))

def tourneyTree {m : Nat} (z : Fin m) : Nat→List (Fin m)→(WinnerRecord m→SmallTree m)→SmallTree m
  | 0,xs,K => K (xs.headD z,[])
  | d+1,xs,K => if xs.length≤1 then K (xs.headD z,[]) else
    tourneyTree z d (leftHalf xs) (fun a =>
      tourneyTree z d (rightHalf xs) (fun b =>
        .ask a.1 b.1 (K (a.1,b.1::a.2)) (K (b.1,a.1::b.2))))

theorem tourney_eval {m : Nat} (p : Fin m→Key m) (z : Fin m) (d : Nat) (xs : List (Fin m)) (K : WinnerRecord m→SmallTree m) :
    smallEval p (tourneyTree z d xs K) = smallEval p (K (tourneyData p z d xs)) := by
  induction d generalizing xs K with
  | zero => rfl
  | succ d ih =>
    by_cases h:xs.length≤1
    · simp [tourneyTree,tourneyData,h]
    · simp only [tourneyTree,tourneyData,h,ite_false]
      rw [ih,ih]
      unfold winRecord
      by_cases hc:p (tourneyData p z d (leftHalf xs)).1<p (tourneyData p z d (rightHalf xs)).1 <;>
        simp [smallEval,hc]

theorem halves_capacity {m : Nat} (xs : List (Fin m)) (d : Nat) (hlo : 1<xs.length) (hhi : xs.length≤2^(d+1)) :
    0<(leftHalf xs).length ∧ (leftHalf xs).length≤2^d ∧
    0<(rightHalf xs).length ∧ (rightHalf xs).length≤2^d ∧
    (leftHalf xs).length+(rightHalf xs).length=xs.length := by
  rw [pow_succ] at hhi
  simp only [leftHalf,rightHalf,List.length_take,List.length_drop]
  omega

theorem tourney_height {m : Nat} (z : Fin m) (d : Nat) (xs : List (Fin m)) (K : WinnerRecord m→SmallTree m)
    (hlo : 0<xs.length) (hhi : xs.length≤2^d) (c : Nat)
    (hK : ∀ w : WinnerRecord m, w.2.length≤d → smallHeight (K w)≤c) :
    smallHeight (tourneyTree z d xs K)≤xs.length-1+c := by
  induction d generalizing xs K c with
  | zero => simp only [tourneyTree]; have := hK (xs.headD z,[]) (by simp); omega
  | succ d ih =>
    by_cases h:xs.length≤1
    · simp only [tourneyTree,h,ite_true]; have := hK (xs.headD z,[]) (by simp); omega
    · simp only [tourneyTree,h,ite_false]
      obtain ⟨hl1,hl2,hr1,hr2,hs⟩ := halves_capacity xs d (by omega) hhi
      have hh : ∀ a : WinnerRecord m, a.2.length≤d →
          smallHeight (tourneyTree z d (rightHalf xs) (fun b => .ask a.1 b.1 (K (a.1,b.1::a.2)) (K (b.1,a.1::b.2)))) ≤
          (rightHalf xs).length+c := by
        intro a ha
        have hb := ih (rightHalf xs) (fun b => .ask a.1 b.1 (K (a.1,b.1::a.2)) (K (b.1,a.1::b.2))) hr1 hr2 (c+1) (by
          intro b hb
          have h1 := hK (a.1,b.1::a.2) (by simp; omega)
          have h2 := hK (b.1,a.1::b.2) (by simp; omega)
          change max (smallHeight (K (a.1,b.1::a.2))) (smallHeight (K (b.1,a.1::b.2))) + 1 ≤ c+1
          omega)
        omega
      have hh2:=ih (leftHalf xs) _ hl1 hl2 ((rightHalf xs).length+c) hh
      omega

-- Evidence required of the returned record. Each contestant except the
-- winner lies above at least one directly beaten opponent; this certifies
-- the second smallest among those opponents. No distinctness of opponent
-- list is needed for the upper bound, but the actual bracket has it.
def TournamentEvidence {m : Nat} (p : Fin m→Key m) (xs : List (Fin m)) (w : WinnerRecord m) : Prop :=
  w.1∈xs ∧ (∀ z∈xs, p w.1≤p z) ∧
  (∀ z∈w.2, z∈xs ∧ p w.1<p z) ∧
  (∀ z∈xs, z≠w.1 → ∃ a∈w.2, p a≤p z)

def scanSmall {m : Nat} (a : Fin m) : List (Fin m)→SmallTree m
  | [] => .leaf a
  | b::bs => .ask a b (scanSmall a bs) (scanSmall b bs)

def secondFinish {m : Nat} (w : WinnerRecord m) : SmallTree m :=
  match w.2 with
  | [] => .leaf w.1
  | a::rest => scanSmall a rest

theorem scanSmall_height {m : Nat} (a : Fin m) (xs : List (Fin m)) : smallHeight (scanSmall a xs)=xs.length := by
  induction xs generalizing a <;> simp_all [scanSmall,smallHeight]

theorem secondFinish_height {m : Nat} (w : WinnerRecord m) : smallHeight (secondFinish w)=w.2.length-1 := by
  cases w with
  | mk a xs => cases xs <;> simp [secondFinish,scanSmall_height,smallHeight]

def tournamentSecond {m : Nat} (hm : 2≤m) (d : Nat) : SmallTree m :=
  tourneyTree (zeroPair (by omega)) d (List.finRange m) secondFinish

theorem tournament_second_height {m : Nat} (hm : 2≤m) (d : Nat) (hcap : m≤2^d) :
    smallHeight (tournamentSecond hm d)≤m-1+(d-1) := by
  unfold tournamentSecond
  have ha:=tourney_height (zeroPair (by omega : 0<m)) d (List.finRange m) secondFinish (by simpa using (show 0<m by omega)) (by simpa using hcap) (d-1) (by intro w hw; rw [secondFinish_height]; omega)
  simpa using ha

-- Remaining genuine semantic obligation: prove tourneyData satisfies
-- TournamentEvidence by induction on the two nonempty balanced halves
-- and p injective; then scanSmall returns a minimum opponent and
-- SmallCorrect follows since the global minimum and rank1 both occur.
-- The native height/eval candidate above is not yet compiler-checked.
#print axioms tourney_eval
#print axioms tournament_second_height
end MatchingCount.RankTwo.AnnZero.ExactCandidate
