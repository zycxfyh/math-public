import P113GlobalOrderTwo

/-! Candidate only: the even-arity part of the original degree-three
global term obstruction, using three new exact fixed ten-letter trades.
No reconstruction claim at arity seven and no odd-arity classification. -/
namespace P113Ternary
open Letter OriginalBh

def trialD8L : List Letter := [o,x,o,o,x,o,x,x,o,o]
def trialD8R : List Letter := [o,o,x,x,o,x,o,o,x,o]
def trialD70L : List Letter := [x,o,o,o,x,x,o,o,o,o]
def trialD70R : List Letter := [o,x,x,o,o,o,x,o,o,o]
def trialD72L : List Letter := [o,o,x,o,o,o,x,x,o,o]
def trialD72R : List Letter := [o,o,o,x,x,o,o,o,x,o]

theorem trialD8_deck (n:ℕ) (hn:n≤3) :
    (trialD8L.sublistsLen n).Perm (trialD8R.sublistsLen n) := by
  have h:n=0 ∨ n=1 ∨ n=2 ∨ n=3 := by omega
  rcases h with h|h|h|h <;> rw [h] <;> decide +kernel

theorem trialD70_deck (n:ℕ) (hn:n≤3) :
    (trialD70L.sublistsLen n).Perm (trialD70R.sublistsLen n) := by
  have h:n=0 ∨ n=1 ∨ n=2 ∨ n=3 := by omega
  rcases h with h|h|h|h <;> rw [h] <;> decide +kernel

theorem trialD72_deck (n:ℕ) (hn:n≤3) :
    (trialD72L.sublistsLen n).Perm (trialD72R.sublistsLen n) := by
  have h:n=0 ∨ n=1 ∨ n=2 ∨ n=3 := by omega
  rcases h with h|h|h|h <;> rw [h] <;> decide +kernel

/-- Direct actual indexed deck comparison, not merely a flip-support
observation. Map the sublist permutations through the existing bridge. -/
theorem global_three_comparison {r q N:ℕ} {A:Type*} [DecidableEq A]
    (M:ProjectionModel A q) (hq:(8:ℤ)∣(q:ℤ)) (t:Tm r)
    (h:GlobalModSym t M.m (M.pick o) 3 N) (u v:List Letter)
    (hu:u.length=r) (hv:v.length=r)
    (hd:∀ n,n≤3→(u.sublistsLen n).Perm (v.sublistsLen n)) :
    (occupiedSum t.coeff 0 u-occupiedSum t.coeff 0 v)%8=0 := by
  have hc := h (u.map M.pick) (v.map M.pick) (by simpa using hu) (by simpa using hv)
    (by
      intro p hp
      apply congrArg (fun a:ℕ=>a%N)
      rw [deck_map,deck_map]
      exact List.perm_iff_count.mp ((hd p.length hp).map (List.map M.pick)) p)
  rw [←t.evalTest_eq_evalList M u,←t.evalTest_eq_evalList M v] at hc
  have hpi := congrArg M.pi hc
  rw [t.projection_test M u,t.projection_test M v] at hpi
  have hz := sub_eq_zero.mpr hpi
  rw [←Int.cast_sub] at hz
  exact Int.emod_eq_zero_of_dvd
    (hq.trans ((ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp hz))

/-- Six exact coefficient rows yield the constant row four modulo eight.
The newly added three comparisons are binary projected words; the three
support rows are the previously verified ternary words at the shown shifts. -/
theorem no_order3_ten {q N:ℕ} {A:Type*} [DecidableEq A]
    (M:ProjectionModel A q) (hq:(8:ℤ)∣(q:ℤ)) (t:Tm 10) :
    ¬GlobalModSym t M.m (M.pick o) 3 N := by
  intro h
  have ho:=observations_from_global t M (d:=8) hq h
  have hs1:=observed_at_window ho w8_sym 1 (by decide)
  have hs2:=observed_at_window ho w8_sym 2 (by decide)
  have ht0:=observed_at_window ho t10_sym 0 (by decide)
  have hd8:=global_three_comparison M hq t h trialD8L trialD8R
    (by decide) (by decide) trialD8_deck
  have hd70:=global_three_comparison M hq t h trialD70L trialD70R
    (by decide) (by decide) trialD70_deck
  have hd72:=global_three_comparison M hq t h trialD72L trialD72R
    (by decide) (by decide) trialD72_deck
  have he:block t.coeff 0 10%2=0 := by
    simp [occupiedSum,w8,t10,trialD8L,trialD8R,trialD70L,trialD70R,
      trialD72L,trialD72R,Nat.add_assoc] at hs1 hs2 ht0 hd8 hd70 hd72
    simp [block]
    omega
  rw [t.coeff_sum] at he
  omega

theorem no_order3_eight {q N:ℕ} {A:Type*} [DecidableEq A]
    (M:ProjectionModel A q) (hq:(8:ℤ)∣(q:ℤ)) (t:Tm 8) :
    ¬GlobalModSym t M.m (M.pick o) 3 N := by
  intro h
  have ho:=observations_from_global t M (d:=8) hq h
  have hs:=observed_at_window ho w8_sym 0 (by decide)
  have hh:block t.coeff 0 8%8=0 := by
    simpa [occupiedSum,w8,block] using hs
  rw [t.coeff_sum] at hh
  omega

theorem no_order3_twelve {q N:ℕ} {A:Type*} [DecidableEq A]
    (M:ProjectionModel A q) (hq:(8:ℤ)∣(q:ℤ)) (t:Tm 12) :
    ¬GlobalModSym t M.m (M.pick o) 3 N := by
  intro h
  have ho:=observations_from_global t M (d:=8) hq h
  have hs:=observed_at_window ho w12_sym 0 (by decide)
  have hh:block t.coeff 0 12%8=0 := by
    simpa [occupiedSum,w12,block] using hs
  rw [t.coeff_sum] at hh
  omega

theorem original_order3_even {h r N:ℕ} (hh:3≤h) (hr:8≤r)
    (he:r%2=0) (t:Tm r) :
    ¬GlobalModSym t (@OriginalBh.m h) (eO:B h) 3 N := by
  have hs:r=8 ∨ r=10 ∨ r=12 ∨ 14≤r := by omega
  rcases hs with rfl|rfl|rfl|h14
  · exact no_order3_eight (model (h:=h)) (eight_dvd_power hh) t
  · exact no_order3_ten (model (h:=h)) (eight_dvd_power hh) t
  · exact no_order3_twelve (model (h:=h)) (eight_dvd_power hh) t
  · exact original_order3 hh h14 t

#print axioms trialD8_deck
#print axioms trialD70_deck
#print axioms trialD72_deck
#print axioms global_three_comparison
#print axioms no_order3_ten
#print axioms original_order3_even
end P113Ternary
