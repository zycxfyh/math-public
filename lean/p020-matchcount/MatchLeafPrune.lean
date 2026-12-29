import MatchLeafAddress
namespace MatchingCount.DenseLeaf

open Classical in
noncomputable def trim {m : Nat} (P : Order m → Prop) : Tree m → Tree m
  | .leaf x => .leaf x
  | .ask a b y n =>
    if ∃ p, P p ∧ p a < p b then
      if ∃ p, P p ∧ p b ≤ p a then
        .ask a b (trim (fun p => P p ∧ p a < p b) y)
          (trim (fun p => P p ∧ p b ≤ p a) n)
      else trim (fun p => P p ∧ p a < p b) y
    else trim (fun p => P p ∧ p b ≤ p a) n

theorem trim_eval {m : Nat} (P : Order m → Prop) (t : Tree m)
    (p : Order m) (hp : P p) : eval p (trim P t) = eval p t := by
  classical
  induction t generalizing P with
  | leaf _ => rfl
  | ask a b y n iy inn =>
    by_cases h : p a < p b
    · have he : ∃ q, P q ∧ q a < q b := ⟨p,hp,h⟩
      by_cases hn : ∃ q, P q ∧ q b ≤ q a
      · simpa [trim,he,hn,eval,h] using iy (fun q=>P q ∧ q a<q b) (And.intro hp h)
      · simpa [trim,he,hn,eval,h] using iy (fun q=>P q ∧ q a<q b) (And.intro hp h)
    · have hn : ∃ q, P q ∧ q b ≤ q a := ⟨p,hp,le_of_not_gt h⟩
      by_cases he : ∃ q, P q ∧ q a < q b
      · simpa [trim,he,hn,eval,h] using inn (fun q=>P q ∧ q b≤q a) (And.intro hp (le_of_not_gt h))
      · simpa [trim,he,hn,eval,h] using inn (fun q=>P q ∧ q b≤q a) (And.intro hp (le_of_not_gt h))

open Classical in
noncomputable def liveLeaves {m : Nat} (P : Order m → Prop) : Tree m → Nat
  | .leaf _ => if ∃ p, P p then 1 else 0
  | .ask a b y n =>
    liveLeaves (fun p => P p ∧ p a < p b) y +
    liveLeaves (fun p => P p ∧ p b ≤ p a) n

theorem live_empty {m : Nat} (P : Order m → Prop) (t : Tree m)
    (h : ¬ ∃ p, P p) : liveLeaves P t = 0 := by
  classical
  induction t generalizing P with
  | leaf _ => simp [liveLeaves,h]
  | ask a b y n iy inn =>
    have hy : ¬ ∃ p, P p ∧ p a < p b := fun ⟨p,hp,_⟩ => h ⟨p,hp⟩
    have hn : ¬ ∃ p, P p ∧ p b ≤ p a := fun ⟨p,hp,_⟩ => h ⟨p,hp⟩
    simp [liveLeaves,iy _ hy,inn _ hn]

theorem live_lower {m : Nat} (P : Order m → Prop) (t : Tree m)
    (he : ∃ p, P p) (d : Nat)
    (h : ∀ p, P p → d ≤ actualCost p (trim P t)) :
    2^d ≤ liveLeaves P t := by
  classical
  induction t generalizing P d with
  | leaf _ =>
    obtain ⟨p,hp⟩ := he
    have hd : d=0 := by simpa [trim,actualCost] using h p hp
    simp [liveLeaves,show ∃ q,P q from ⟨p,hp⟩,hd]
  | ask a b y n iy inn =>
    let Y : Order m → Prop := fun p=>P p ∧ p a < p b
    let N : Order m → Prop := fun p=>P p ∧ p b ≤ p a
    by_cases hy : ∃ p, Y p <;> by_cases hn : ∃ p, N p
    · cases d with
      | zero =>
        have hy' := iy Y hy 0 (fun _ _=>Nat.zero_le _)
        simp only [liveLeaves]
        change 1 ≤ liveLeaves Y y + liveLeaves N n
        omega
      | succ d =>
        have hY : ∀ p, Y p → d ≤ actualCost p (trim Y y) := by
          intro p hp
          have H := h p hp.1
          simp [trim,show (∃ p,P p ∧ p a < p b) from hy,
            show (∃ p,P p ∧ p b ≤ p a) from hn,actualCost,hp.2,Y,N] at H
          omega
        have hN : ∀ p, N p → d ≤ actualCost p (trim N n) := by
          intro p hp
          have H := h p hp.1
          simp [trim,show (∃ p,P p ∧ p a < p b) from hy,
            show (∃ p,P p ∧ p b ≤ p a) from hn,actualCost,not_lt_of_ge hp.2,Y,N] at H
          omega
        have h1:=iy Y hy d hY
        have h2:=inn N hn d hN
        change 2^(d+1) ≤ liveLeaves Y y+liveLeaves N n
        rw [pow_succ]
        omega
    · have hY : ∀ p, Y p → d ≤ actualCost p (trim Y y) := by
        intro p hp
        have H:=h p hp.1
        simpa [trim,show (∃ p,P p ∧ p a < p b) from hy,
          show ¬ (∃ p,P p ∧ p b ≤ p a) from hn,Y,N] using H
      have h1:=iy Y hy d hY
      change 2^d ≤ liveLeaves Y y+liveLeaves N n
      omega
    · have hN : ∀ p, N p → d ≤ actualCost p (trim N n) := by
        intro p hp
        have H:=h p hp.1
        simpa [trim,show ¬ (∃ p,P p ∧ p a < p b) from hy,N] using H
      have h1:=inn N hn d hN
      change 2^d ≤ liveLeaves Y y+liveLeaves N n
      omega
    · obtain ⟨p,hp⟩:=he
      by_cases h:p a<p b
      · exact False.elim (hy ⟨p,hp,h⟩)
      · exact False.elim (hn ⟨p,hp,le_of_not_gt h⟩)

theorem live_upper {m : Nat} (P : Order m → Prop) (t : Tree m) :
    liveLeaves P t ≤ 2^(height t) := by
  classical
  induction t generalizing P with
  | leaf _ => simp [liveLeaves,height]; split <;> omega
  | ask a b y n iy inn =>
    have hy:=iy (fun p=>P p ∧ p a < p b)
    have hn:=inn (fun p=>P p ∧ p b ≤ p a)
    have hy': 2^(height y) ≤ 2^(max (height y) (height n)) :=
      Nat.pow_le_pow_right (by omega) (le_max_left _ _)
    have hn': 2^(height n) ≤ 2^(max (height y) (height n)) :=
      Nat.pow_le_pow_right (by omega) (le_max_right _ _)
    simp only [liveLeaves,height,pow_succ]
    omega

theorem family_live_bound {m : Nat} {ι : Type*} [DecidableEq ι]
    (I : Finset ι) (F : ι → Order m → Prop) (P : Order m → Prop) (t : Tree m)
    (hsub : ∀ i∈I, ∀ p, F i p → P p)
    (hsep : ∀ i∈I, ∀ j∈I, ∀ p q, F i p → F j q →
      address p t = address q t → i=j) :
    ∑ i∈I, liveLeaves (F i) t ≤ liveLeaves P t := by
  classical
  induction t generalizing F P with
  | leaf x =>
    by_cases he : ∃ p,P p
    · by_cases hne : ∃ i∈I, ∃ p,F i p
      · obtain ⟨i,hi,p,hp⟩:=hne
        have hsum : ∑ j∈I, liveLeaves (F j) (.leaf x) = 1 := by
          rw [Finset.sum_eq_single i]
          · simp [liveLeaves,show ∃ q,F i q from ⟨p,hp⟩]
          · intro j hj hji
            have hno : ¬ ∃ q, F j q := by
              rintro ⟨q,hq⟩
              exact hji (hsep j hj i hi q p hq hp rfl)
            simp [liveLeaves,hno]
          · exact fun hni=>False.elim (hni hi)
        rw [hsum]
        simp [liveLeaves,he]
      · have hz : ∀ i∈I, liveLeaves (F i) (.leaf x)=0 := by
          intro i hi
          apply live_empty
          intro hex
          exact hne ⟨i,hi,hex⟩
        rw [Finset.sum_eq_zero hz]
        exact Nat.zero_le _
    · have hz : ∀ i∈I, liveLeaves (F i) (.leaf x)=0 := by
        intro i hi
        apply live_empty
        rintro ⟨p,hp⟩
        exact he ⟨p,hsub i hi p hp⟩
      rw [Finset.sum_eq_zero hz]
      exact Nat.zero_le _
  | ask a b y n iy inn =>
    have H1 := iy (fun i p=>F i p ∧ p a<p b) (fun p=>P p ∧ p a<p b)
      (fun i hi p hp=>⟨hsub i hi p hp.1,hp.2⟩)
      (by
        intro i hi j hj p q hp hq he
        apply hsep i hi j hj p q hp.1 hq.1
        simp [address,hp.2,hq.2,he])
    have H2 := inn (fun i p=>F i p ∧ p b≤p a) (fun p=>P p ∧ p b≤p a)
      (fun i hi p hp=>⟨hsub i hi p hp.1,hp.2⟩)
      (by
        intro i hi j hj p q hp hq he
        apply hsep i hi j hj p q hp.1 hq.1
        simp [address,not_lt_of_ge hp.2,not_lt_of_ge hq.2,he])
    simp only [liveLeaves,Finset.sum_add_distrib]
    omega

#print axioms trim_eval
#print axioms live_lower
#print axioms family_live_bound
end MatchingCount.DenseLeaf


