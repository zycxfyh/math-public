import P113OriginalArity

/-! New uncompiled increment, no change to the old native binary/ternary
deck objects or frozen original term bridge. -/
namespace P113Ternary
open Letter

def tradeLeft : List Letter := [x,o,o,o,x]
def tradeRight : List Letter := [o,x,o,x,o]

/-- Native indexed decks through degree two, including repeated patterns. -/
theorem trade_deck_perm (n : ℕ) (hn : n≤2) :
    (tradeLeft.sublistsLen n).Perm (tradeRight.sublistsLen n) := by
  have hh : n=0 ∨ n=1 ∨ n=2 := by omega
  rcases hh with hh|hh|hh <;> rw [hh] <;> decide

theorem trade_deck_map {A : Type*} [DecidableEq A] (f : Letter→A)
    (p : List A) (hp : p.length≤2) :
    ((tradeLeft.map f).sublistsLen p.length).count p =
    ((tradeRight.map f).sublistsLen p.length).count p := by
  rw [deck_map,deck_map]
  exact List.perm_iff_count.mp ((trade_deck_perm p.length hp).map (List.map f)) p

theorem five_extra_observation {q N : ℕ} {A : Type*} [DecidableEq A]
    (M : ProjectionModel A q) (hq : (8:ℤ)∣(q:ℤ)) (t : Tm 5)
    (h : GlobalModSym t M.m (M.pick o) 2 N) :
    (t.coeff 0+t.coeff 4-(t.coeff 1+t.coeff 3))%8=0 := by
  have he := h (tradeLeft.map M.pick) (tradeRight.map M.pick)
    (by simp [tradeLeft]) (by simp [tradeRight])
    (fun p hp=>congrArg (fun a:ℕ=>a%N) (trade_deck_map M.pick p hp))
  rw [←t.evalTest_eq_evalList M tradeLeft,←t.evalTest_eq_evalList M tradeRight] at he
  have hpi := congrArg M.pi he
  rw [t.projection_test M tradeLeft,t.projection_test M tradeRight] at hpi
  have hz := sub_eq_zero.mpr hpi
  rw [←Int.cast_sub] at hz
  have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp hz
  have hh := Int.emod_eq_zero_of_dvd (hq.trans hd)
  simp [tradeLeft,tradeRight,occupiedSum] at hh ⊢
  omega

/-- The weaker flip-support observations alone do NOT imply this at five:
the extra global two-word comparison is indispensable. -/
theorem five_global_total_even {f : ℕ→ℤ} (h : ObservesAt 2 8 5 f)
    (hextra : (f 0+f 4-(f 1+f 3))%8=0) : block f 0 5%2=0 := by
  obtain ⟨h4,h5,_,_⟩ := pair_observations2 h
  have ha := h4 0 (by decide)
  have hb := h4 1 (by decide)
  have hc := h5 0 (by decide)
  simp [pairSum] at ha hb hc
  simp [block]
  omega

theorem no_order2_term_five {q N : ℕ} {A : Type*} [DecidableEq A]
    (M : ProjectionModel A q) (hq : (8:ℤ)∣(q:ℤ)) (t : Tm 5) :
    ¬GlobalModSym t M.m (M.pick o) 2 N := by
  intro h
  have ho := observations_from_global t M (d:=8) hq h
  have he := five_global_total_even ho (five_extra_observation M hq t h)
  rw [t.coeff_sum] at he
  omega

theorem no_order2_term_all_four {r q N : ℕ} {A : Type*} [DecidableEq A]
    (M : ProjectionModel A q) (hq : (8:ℤ)∣(q:ℤ)) (hr : 4≤r) (t : Tm r) :
    ¬GlobalModSym t M.m (M.pick o) 2 N := by
  by_cases hf : r=5
  · subst r
    exact no_order2_term_five M hq t
  · exact no_order2_term M hq (by omega) t

theorem original_order2_onset_four {h r N : ℕ} (hh : 3≤h) (hr : 4≤r)
    (t : Tm r) :
    ¬GlobalModSym t (@OriginalBh.m h) (OriginalBh.eO : OriginalBh.B h) 2 N :=
  no_order2_term_all_four (OriginalBh.model (h:=h)) (eight_dvd_power hh) hr t

#print axioms trade_deck_perm
#print axioms five_extra_observation
#print axioms five_global_total_even
#print axioms no_order2_term_five
#print axioms original_order2_onset_four
end P113Ternary
