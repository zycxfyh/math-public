import MatchExactZeroTournament
namespace MatchingCount.RankTwo.AnnZero.ExactCandidate

theorem combine_evidence {m : Nat} (p : Fin m→Key m) (hi : Function.Injective p)
    (xs ys : List (Fin m)) (a b : WinnerRecord m) (hd : xs.Disjoint ys)
    (ha : TournamentEvidence p xs a) (hb : TournamentEvidence p ys b) :
    TournamentEvidence p (xs++ys) (winRecord p a b) := by
  obtain ⟨ham,hamin,hal,hab⟩:=ha
  obtain ⟨hbm,hbmin,hbl,hbb⟩:=hb
  have hne:a.1≠b.1:=fun he=>List.disjoint_left.mp hd ham (he.symm ▸ hbm)
  unfold winRecord
  by_cases h:p a.1<p b.1
  · simp only [h,ite_true]
    refine ⟨List.mem_append_left _ ham,?_,?_,?_⟩
    · intro z hz
      rcases List.mem_append.mp hz with hz|hz
      · exact hamin z hz
      · exact (le_of_lt h).trans (hbmin z hz)
    · intro z hz
      rcases List.mem_cons.mp hz with he|hz
      · subst z; exact ⟨List.mem_append_right _ hbm,h⟩
      · exact ⟨List.mem_append_left _ (hal z hz).1,(hal z hz).2⟩
    · intro z hz hn
      rcases List.mem_append.mp hz with hz|hz
      · obtain ⟨c,hc,hv⟩:=hab z hz hn
        exact ⟨c,List.mem_cons_of_mem _ hc,hv⟩
      · exact ⟨b.1,by simp,hbmin z hz⟩
  · simp only [h,ite_false]
    have hba : p b.1<p a.1 := lt_of_le_of_ne (le_of_not_gt h) (fun he=>hne (hi he.symm))
    refine ⟨List.mem_append_right _ hbm,?_,?_,?_⟩
    · intro z hz
      rcases List.mem_append.mp hz with hz|hz
      · exact (le_of_lt hba).trans (hamin z hz)
      · exact hbmin z hz
    · intro z hz
      rcases List.mem_cons.mp hz with he|hz
      · subst z; exact ⟨List.mem_append_left _ ham,hba⟩
      · exact ⟨List.mem_append_right _ (hbl z hz).1,(hbl z hz).2⟩
    · intro z hz hn
      rcases List.mem_append.mp hz with hz|hz
      · exact ⟨a.1,by simp,hamin z hz⟩
      · obtain ⟨c,hc,hv⟩:=hbb z hz hn
        exact ⟨c,List.mem_cons_of_mem _ hc,hv⟩

theorem singleton_evidence {m : Nat} (p : Fin m→Key m) (z : Fin m) (xs : List (Fin m))
    (hlo : 0<xs.length) (hhi : xs.length≤1) : TournamentEvidence p xs (xs.headD z,[]) := by
  cases xs with
  | nil => simp at hlo
  | cons a tail =>
    have htail : tail.length=0 := by simp only [List.length_cons] at hhi; omega
    have he : tail=[] := List.length_eq_zero_iff.mp htail
    subst tail
    simp [TournamentEvidence]

theorem tourney_evidence {m : Nat} (p : Fin m→Key m) (hi : Function.Injective p) (z : Fin m) (d : Nat) (xs : List (Fin m))
    (hn : xs.Nodup) (hlo : 0<xs.length) (hhi : xs.length≤2^d) : TournamentEvidence p xs (tourneyData p z d xs) := by
  induction d generalizing xs with
  | zero => simpa [tourneyData] using singleton_evidence p z xs hlo (by simpa using hhi)
  | succ d ih =>
    by_cases h:xs.length≤1
    · simpa [tourneyData,h] using singleton_evidence p z xs hlo h
    · simp only [tourneyData,h,ite_false]
      obtain ⟨hl1,hl2,hr1,hr2,hs⟩:=halves_capacity xs d (by omega) hhi
      have he : leftHalf xs++rightHalf xs=xs := List.take_append_drop _ _
      have hnd : (leftHalf xs++rightHalf xs).Nodup := by rw [he]; exact hn
      obtain ⟨hnl,hnr,hd⟩:=List.nodup_append'.mp hnd
      have ha:=ih (leftHalf xs) hnl hl1 hl2
      have hb:=ih (rightHalf xs) hnr hr1 hr2
      have hh:=combine_evidence p hi _ _ _ _ hd ha hb
      rwa [he] at hh

theorem scanSmall_mem {m : Nat} (p : Fin m→Key m) (a : Fin m) (xs : List (Fin m)) : smallEval p (scanSmall a xs)∈a::xs := by
  induction xs generalizing a with
  | nil => simp [scanSmall,smallEval]
  | cons b bs ih =>
    by_cases h:p a<p b
    · simp only [scanSmall,smallEval,h,ite_true,List.mem_cons]
      have hh:=ih a
      simp only [List.mem_cons] at hh
      tauto
    · simp only [scanSmall,smallEval,h,ite_false,List.mem_cons]
      have hh:=ih b
      simp only [List.mem_cons] at hh
      tauto

theorem scanSmall_min {m : Nat} (p : Fin m→Key m) (a : Fin m) (xs : List (Fin m)) :
    ∀ j∈a::xs,p (smallEval p (scanSmall a xs))≤p j := by
  induction xs generalizing a with
  | nil => intro j hj; simp at hj; subst j; simp [scanSmall,smallEval]
  | cons b bs ih =>
    intro j hj
    simp only [List.mem_cons] at hj
    by_cases h:p a<p b
    · simp only [scanSmall,smallEval,h,ite_true]
      rcases hj with he|he|hj
      · rw [he]; exact ih a a (by simp)
      · rw [he]; exact (ih a a (by simp)).trans (le_of_lt h)
      · exact ih a j (by simp [hj])
    · simp only [scanSmall,smallEval,h,ite_false]
      rcases hj with he|he|hj
      · rw [he]; exact (ih b b (by simp)).trans (le_of_not_gt h)
      · rw [he]; exact ih b b (by simp)
      · exact ih b j (by simp [hj])

theorem tournament_second_correct {m : Nat} (hm : 2≤m) (d : Nat) (hcap : m≤2^d) : SmallCorrect hm (tournamentSecond hm d) := by
  intro p hi h0 h1
  obtain ⟨a,ha⟩:=h0
  obtain ⟨b,hb⟩:=h1
  let xs:=List.finRange m
  let z:=zeroPair (by omega : 0<m)
  let w:=tourneyData p z d xs
  have hE : TournamentEvidence p xs w := tourney_evidence p hi z d xs (by exact List.nodup_finRange m) (by simp [xs]; omega) (by simpa [xs] using hcap)
  obtain ⟨hw,hmin,hlose,hcover⟩:=hE
  have hzero : (p w.1).val=0 := by
    have hh:=hmin a (by simp [xs])
    rw [ha] at hh
    change (p w.1).val≤0 at hh
    omega
  have hne:b≠w.1 := by intro he; have hv:=congrArg (fun j=>(p j).val) he; rw [hb,hzero] at hv; change 1=0 at hv; omega
  obtain ⟨u,hu,hul⟩ := hcover b (by simp [xs]) hne
  have hnon : w.2≠[] := by intro he; rw [he] at hu; simp at hu
  change p (smallEval p (tourneyTree z d xs secondFinish)) = _
  rw [tourney_eval]
  change p (smallEval p (secondFinish w))=target (by omega : 0<m)
  cases hwlist : w.2 with
  | nil => exact False.elim (hnon hwlist)
  | cons v vs =>
    have hv : u∈v::vs := by simpa only [hwlist] using hu
    have hsmall := scanSmall_min p v vs u hv
    have hmem : smallEval p (scanSmall v vs) ∈ w.2 := by rw [hwlist]; exact scanSmall_mem p v vs
    have hgt := (hlose _ hmem).2
    have hle := hsmall.trans hul
    rw [hb] at hle
    apply Fin.ext
    change (p (smallEval p (secondFinish w))).val=1
    simp only [secondFinish,hwlist]
    change (p (smallEval p (scanSmall v vs))).val≤1 at hle
    change (p w.1).val<(p (smallEval p (scanSmall v vs))).val at hgt
    omega

-- Full native conditional implementation under m≤2^d. Setting d to the
-- least such exponent gives the exact constructive upper once the new
-- module has passed the kernel.
theorem balanced_upper {m : Nat} (hm : 2≤m) (d : Nat) (hcap : m≤2^d) :
    ∃ t : Tree m, height t≤2*m+d-2 ∧ Correct (target (by omega : 0<m)) (some 0) [] t := by
  obtain ⟨t,hh,hc⟩:=upper_reduction hm (tournamentSecond hm d) (tournament_second_correct hm d hcap)
  have hd:=tournament_second_height hm d hcap
  have hpos:0<d := by
    by_contra hn
    have he:d=0:=by omega
    rw [he] at hcap
    simp at hcap
    omega
  exact ⟨t,by omega,hc⟩
#print axioms balanced_upper
end MatchingCount.RankTwo.AnnZero.ExactCandidate
