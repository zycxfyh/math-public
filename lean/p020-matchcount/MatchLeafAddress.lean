import MatchGeneralOriginal
namespace MatchingCount.DenseLeaf
open RankTwo GeneralLower GeneralCharge

def address {m : Nat} (p : Order m) : Tree m → List Bool
  | .leaf _ => []
  | .ask a b y n => if p a < p b then true :: address p y else false :: address p n

theorem address_length {m : Nat} (p : Order m) (t : Tree m) :
    (address p t).length = actualCost p t := by
  induction t with
  | leaf _ => rfl
  | ask a b y n iy inn =>
    by_cases h : p a < p b <;> simp [address,actualCost,h,iy,inn] <;> omega

theorem address_agrees {m : Nat} (p q : Order m) (t : Tree m)
    (h : address p t = address q t) :
    ∀ c ∈ trace p t, (p c.1 < p c.2 ↔ q c.1 < q c.2) := by
  induction t with
  | leaf _ => simp [trace]
  | ask a b y n iy inn =>
    by_cases hp : p a < p b <;> by_cases hq : q a < q b
    · have ht : address p y = address q y := by simpa [address,hp,hq] using h
      intro c hc
      simp only [trace,hp,if_true,List.mem_cons] at hc
      rcases hc with rfl|hc
      · simp [hp,hq]
      · exact iy ht c hc
    · simp [address,hp,hq] at h
    · simp [address,hp,hq] at h
    · have ht : address p n = address q n := by simpa [address,hp,hq] using h
      intro c hc
      simp only [trace,hp,if_false,List.mem_cons] at hc
      rcases hc with rfl|hc
      · simp [hp,hq]
      · exact inn ht c hc

theorem address_eval {m : Nat} (p q : Order m) (t : Tree m)
    (h : address p t = address q t) : eval p t = eval q t := by
  exact (trace_agreement p q t (address_agrees p q t h)).symm

def top {m : Nat} (p : Order m) (k : Key m) : Finset (Key m) :=
  Finset.univ.filter fun x => p x ≤ k

theorem top_card {m : Nat} (p : Order m) (hi : Function.Injective p) (k : Key m) :
    (top p k).card = k.val+1 := by
  let e : Key m ≃ Key m := Equiv.ofBijective p ⟨hi, Finite.surjective_of_injective hi⟩
  let w := e.symm k
  have hw : p w=k := e.apply_symm_apply k
  have hEq : top p k = insert w (FullPair.beforeSet (fun x=>(p x).val) w) := by
    ext x
    simp only [top,FullPair.beforeSet,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,hw]
    constructor
    · intro hx
      rcases lt_or_eq_of_le hx with h|h
      · exact Or.inr h
      · exact Or.inl (hi (h.trans hw.symm))
    · rintro (rfl|hx)
      · rw [hw]
      · exact le_of_lt hx
  rw [hEq,Finset.card_insert_of_notMem (by simp [FullPair.beforeSet]),FullPair.before_card p hi w,hw]

theorem upward_of_charged {m : Nat} {p : Order m} {k x : Key m}
    {c : Constraint m} (hx : p x < k) (h : charged p k c = some x) :
    ∃ y, p x < p y ∧ p y ≤ k ∧
      (c=(x,y) ∨ c=(y,x)) := by
  have hxv : (p x).val < k.val := hx
  rcases c with ⟨a,b⟩
  change charge (fun z=>(p z).val) (k.val+1) (a,b) = some x at h
  by_cases hab : (p a).val < (p b).val
  · by_cases hb : (p b).val < k.val+1
    · have he : a=x := Option.some.inj (by simpa [charge,hab,hb] using h)
      subst a
      exact ⟨b,hab,Nat.le_of_lt_succ hb,Or.inl rfl⟩
    · have he : b=x := Option.some.inj (by simpa [charge,hab,hb] using h)
      subst b
      omega
  · by_cases hba : (p b).val < (p a).val
    · by_cases ha : (p a).val < k.val+1
      · have he : b=x := Option.some.inj (by simpa [charge,hab,hba,ha] using h)
        subst b
        exact ⟨a,hba,Nat.le_of_lt_succ ha,Or.inr rfl⟩
      · have he : a=x := Option.some.inj (by simpa [charge,hab,hba,ha] using h)
        subst a
        omega
    · simp [charge,hab,hba] at h

theorem same_address_top {m : Nat} (k : Key m) (ann : Option Nat)
    (t : Tree m) (hc : Correct k ann [] t)
    (p q : Order m) (hp : Legal k ann p) (hq : Legal k ann q)
    (ha : address p t = address q t) : top p k = top q k := by
  let w := eval p t
  have hw : p w=k := hc p hp (by simp [Respects])
  have hqw : q w=k := by
    change q (eval p t)=k
    rw [address_eval p q t ha]
    exact hc q hq (by simp [Respects])
  have H : ∀ d : Nat, ∀ x : Key m, p x ≤ k →
      k.val-(p x).val=d → q x ≤ k := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro x hx hd
      by_cases he : p x=k
      · have e : x=w := hp.1 (he.trans hw.symm)
        simpa [e,hqw]
      have hlt : p x<k := lt_of_le_of_ne hx he
      obtain ⟨c,hc',hcharge⟩ := List.mem_map.mp (earlier_charged p k ann hp t hc x hlt)
      obtain ⟨y,hxy,hy,hs⟩ := upward_of_charged hlt hcharge
      have hxyv : (p x).val < (p y).val := hxy
      have hyv : (p y).val ≤ k.val := hy
      have hqyv : k.val-(p y).val < d := by omega
      have hqy : q y ≤ k := ih (k.val-(p y).val) hqyv y hy rfl
      have hag := address_agrees p q t ha c hc'
      have hqxy : q x < q y := by
        rcases hs with rfl|rfl
        · exact hag.mp hxy
        · by_contra hn
          have hne : q y ≠ q x := fun E => (ne_of_gt hxy) (congrArg p (hq.1 E))
          have hlt' : q y < q x := lt_of_le_of_ne (le_of_not_gt hn) hne
          exact (not_lt_of_ge (le_of_lt hxy)) (hag.mpr hlt')
      exact (le_of_lt hqxy).trans hqy
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    have hx' : p x≤k := (Finset.mem_filter.mp hx).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ x,H _ x hx' rfl⟩
  · rw [top_card p hp.1,top_card q hq.1]

#print axioms same_address_top
end MatchingCount.DenseLeaf

