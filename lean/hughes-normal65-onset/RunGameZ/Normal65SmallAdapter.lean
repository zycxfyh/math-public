module

public import RunGameZ.FiniteTable3Val
import Mathlib.Tactic
import Mathlib.Order.Interval.Finset.Fin

/-!
# Three-valued normal (6,5) certificate adapter
Adapted from the P/NonW certificate layout in RunGameZ.FiniteTable3Val
(Copyright (c) 2026 Tyler B. Hughes, Apache-2.0).
The original game semantics and label bisimulation are imported unchanged.
Unlike misère, a dead/terminal card is an immediate WIN. Exhaustion is a DRAW.
-/
@[expose] public section
namespace RunGameZ
namespace Normal65Small

def checkReply (allowDraw : Bool) (tbl : BinTree Fin3State) (q : Fin3State) (w : ℕ) : Bool :=
  q.1 || (allowDraw && decide (q.2 = [])) || checkFin3Reply 6 5 tbl q w

def checkReplies (allowDraw : Bool) (tbl : BinTree Fin3State) : List Fin3State → List ℕ → Bool
  | [], [] => true
  | q :: qs, w :: ws => checkReply allowDraw tbl q w && checkReplies allowDraw tbl qs ws
  | _, _ => false

def checkNode (allowDraw : Bool) (tbl : BinTree Fin3State) (st : Fin3State) (ws : List ℕ) : Bool :=
  decide (st.1 = false) && (allowDraw || decide (st.2 ≠ [])) &&
  checkReplies allowDraw tbl (dedupList (allMovesFin3 6 5 st)) ws

def checkTree (allowDraw : Bool) (tbl : BinTree Fin3State) :
    BinTree Fin3State → BinTree (List ℕ) → Bool
  | .empty, .empty => true
  | .node st sl sr, .node ws wl wr =>
    checkNode allowDraw tbl st ws && checkTree allowDraw tbl sl wl && checkTree allowDraw tbl sr wr
  | _, _ => false

theorem checkTree_node {drawOK : Bool} {rt pl pr : BinTree Fin3State}
    {wl wr : BinTree (List ℕ)} {p : Fin3State} {w : List ℕ}
    (h0 : checkNode drawOK rt p w = true)
    (hl : checkTree drawOK rt pl wl = true) (hr : checkTree drawOK rt pr wr = true) :
    checkTree drawOK rt (.node p pl pr) (.node w wl wr) = true := by
  simp [checkTree, h0, hl, hr]

private theorem checkTree_get {drawOK : Bool} {rt t : BinTree Fin3State}
    {wt : BinTree (List ℕ)} (h : checkTree drawOK rt t wt = true) :
    ∀ {i : ℕ} {st : Fin3State}, t.get? i = some st →
      ∃ ws : List ℕ, checkNode drawOK rt st ws = true := by
  induction t generalizing wt with
  | empty => intro i st hg; simp [BinTree.get?] at hg
  | node p pl pr ihl ihr =>
    cases wt with
    | empty => simp [checkTree] at h
    | node ws wl wr =>
      simp only [checkTree, Bool.and_eq_true] at h
      intro i st hg
      cases i with
      | zero => simp only [BinTree.get?, Option.some.injEq] at hg; subst hg; exact ⟨ws, h.1.1⟩
      | succ n =>
        simp only [BinTree.get?] at hg
        split_ifs at hg
        · exact ihl h.1.2 hg
        · exact ihr h.2 hg

private theorem checkReplies_spec {drawOK : Bool} {tbl : BinTree Fin3State}
    {qs : List Fin3State} {ws : List ℕ}
    (h : checkReplies drawOK tbl qs ws = true) {q : Fin3State} (hq : q ∈ qs) :
    ∃ w : ℕ, checkReply drawOK tbl q w = true := by
  induction qs generalizing ws with
  | nil => simp at hq
  | cons q0 qs' ih =>
    cases ws with
    | nil => simp [checkReplies] at h
    | cons w0 ws' =>
      simp only [checkReplies, Bool.and_eq_true] at h
      rcases List.mem_cons.mp hq with rfl | hq
      · exact ⟨w0, h.1⟩
      · exact ih h.2 hq

private theorem checkedSafeReply {α : Type*} [LinearOrder α] [Fintype α]
    {tbl : BinTree Fin3State} {r : List α} {q : Fin3State}
    (hm : Matches3 6 5 r q) {w : ℕ} (hw : checkFin3Reply 6 5 tbl q w = true) :
    ∃ (u : α) (tid : ℕ) (ppos : Fin3State),
      u ∉ r ∧ ¬ IsTerminal 6 5 (r ++ [u]) ∧
      tbl.get? tid = some ppos ∧ Matches3 6 5 (r ++ [u]) ppos := by
  unfold checkFin3Reply at hw
  dsimp only at hw
  set dec := decodeMoveFin3 w
  set fg := dec.1; set bl := dec.2.1; set ab := dec.2.2.1; set target := dec.2.2.2
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
  rcases hw with ⟨⟨hs_pos, hsp_b⟩, ht_match⟩
  cases hget : tbl.get? target with
  | none => simp [hget] at ht_match
  | some ppos =>
    simp only [hget, beq_iff_eq] at ht_match
    have hsp := isValidSplitFin3_sound hsp_b
    obtain ⟨u, hu, hnt', hm'⟩ := matches3_backward (by decide : 6 ≤ 9) (by decide : 5 ≤ 5) hm rfl hs_pos hsp
    rw [ht_match] at hm'
    exact ⟨u, target, ppos, hu, hnt', hget, hm'⟩

private theorem appendNodup {α : Type*} [LinearOrder α] {r : List α} {u : α}
    (hnd : r.Nodup) (hu : u ∉ r) : (r ++ [u]).Nodup := by
  rw [List.nodup_append]
  exact ⟨hnd, List.nodup_singleton u, fun y hy z hz => by
    simp only [List.mem_singleton] at hz; subst hz; exact fun h => hu (h ▸ hy)⟩

private theorem fuelLt {α : Type*} [LinearOrder α] [Fintype α] {r : List α}
    {v u : α} {k : ℕ} (hnd2 : ((r ++ [v]) ++ [u]).Nodup)
    (hlen : Fintype.card α - r.length ≤ k) :
    Fintype.card α - ((r ++ [v]) ++ [u]).length < k := by
  have hsub : ((r ++ [v]) ++ [u]).toFinset ⊆ Finset.univ := Finset.subset_univ _
  have hc1 := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hnd2, Finset.card_univ] at hc1
  simp only [List.length_append, List.length_singleton] at hc1 hlen ⊢
  omega

private theorem noTerminal {α : Type*} [LinearOrder α] [Fintype α]
    {r : List α} {st : Fin3State} (hm : Matches3 6 5 r st) (h : st.1 = false) :
    ∀ u : α, u ∉ r → ¬ IsTerminal 6 5 (r ++ [u]) := by
  intro u hu ht
  have ht' := hm.2.2.2.1.mpr ⟨u, hu, ht⟩
  rw [h] at ht'
  simp at ht'

private theorem deadWins {α : Type*} [LinearOrder α] [Fintype α]
    {r : List α} {st : Fin3State} (hm : Matches3 6 5 r st) (h : st.1 = true) :
    NormalWin 6 5 r := by
  obtain ⟨u, hu, ht⟩ := hm.2.2.2.1.mp h
  exact NormalWin.term u hu ht

theorem verifiedLoss {α : Type*} [LinearOrder α] [Fintype α]
    {tbl : BinTree Fin3State} {wt : BinTree (List ℕ)}
    (hcert : checkTree false tbl tbl wt = true)
    {r : List α} (hnd : r.Nodup) {idx : ℕ} {st : Fin3State}
    (hget : tbl.get? idx = some st) (hm : Matches3 6 5 r st) :
    NormalLoss 6 5 r := by
  suffices ∀ k : ℕ, ∀ r : List α, r.Nodup → Fintype.card α - r.length ≤ k →
      ∀ idx st, tbl.get? idx = some st → Matches3 6 5 r st → NormalLoss 6 5 r by
    exact this (Fintype.card α - r.length) r hnd le_rfl idx st hget hm
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro r hnd hlen idx st hget hm
    obtain ⟨ws, hws⟩ := checkTree_get hcert hget
    have hh : (st.1 = false ∧ st.2 ≠ []) ∧
        checkReplies false tbl (dedupList (allMovesFin3 6 5 st)) ws = true := by
      simpa [checkNode, Bool.and_eq_true] using hws
    have hnt := noTerminal hm hh.1.1
    have hne := (matches3_exists_unused_iff hm).mpr (Or.inr hh.1.2)
    refine NormalLoss.mk hne hnt (fun v hv => ?_)
    obtain ⟨q, hq, hm1⟩ := matches3_forward (by decide : 6 ≤ 9) (by decide : 5 ≤ 5) hm hv (hnt v hv)
    obtain ⟨w, hw⟩ := checkReplies_spec hh.2 (mem_dedupList hq)
    have hrs : q.1 = true ∨ checkFin3Reply 6 5 tbl q w = true := by
      simpa [checkReply, Bool.or_eq_true] using hw
    rcases hrs with hdead | hsafe
    · exact deadWins hm1 hdead
    · obtain ⟨u, tid, ppos, hu, hnt2, hgetp, hm2⟩ := checkedSafeReply hm1 hsafe
      have hnd2 := appendNodup (appendNodup hnd hv) hu
      exact NormalWin.step u hu hnt2 (ih _ (fuelLt hnd2 hlen) _ hnd2 le_rfl tid ppos hgetp hm2)

theorem verifiedNotWin {α : Type*} [LinearOrder α] [Fintype α]
    {tbl : BinTree Fin3State} {wt : BinTree (List ℕ)}
    (hcert : checkTree true tbl tbl wt = true)
    {r : List α} (hnd : r.Nodup) {idx : ℕ} {st : Fin3State}
    (hget : tbl.get? idx = some st) (hm : Matches3 6 5 r st) :
    ¬ NormalWin 6 5 r := by
  suffices ∀ k : ℕ, ∀ r : List α, r.Nodup → Fintype.card α - r.length ≤ k →
      ∀ idx st, tbl.get? idx = some st → Matches3 6 5 r st → ¬ NormalWin 6 5 r by
    exact this (Fintype.card α - r.length) r hnd le_rfl idx st hget hm
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro r hnd hlen idx st hget hm hwin
    obtain ⟨ws, hws⟩ := checkTree_get hcert hget
    have hh : st.1 = false ∧
        checkReplies true tbl (dedupList (allMovesFin3 6 5 st)) ws = true := by
      simpa [checkNode, Bool.and_eq_true] using hws
    cases hwin with
    | term v hv ht => exact noTerminal hm hh.1 v hv ht
    | step v hv hnt1 hloss1 =>
      obtain ⟨q, hq, hm1⟩ := matches3_forward (by decide : 6 ≤ 9) (by decide : 5 ≤ 5) hm hv hnt1
      obtain ⟨w, hw⟩ := checkReplies_spec hh.2 (mem_dedupList hq)
      have hr : (q.1 = true ∨ q.2 = []) ∨ checkFin3Reply 6 5 tbl q w = true := by
        simpa [checkReply, Bool.or_eq_true, Bool.and_eq_true] using hw
      rcases hr with (hdead | hempty) | hsafe
      · exact normal_not_both ⟨deadWins hm1 hdead, hloss1⟩
      · by_cases hdead : q.1 = true
        · exact normal_not_both ⟨deadWins hm1 hdead, hloss1⟩
        · cases hloss1 with
          | mk hne _ _ =>
            rcases (matches3_exists_unused_iff hm1).mp hne with hd | hne2
            · exact hdead hd
            · exact hne2 hempty
      · obtain ⟨u, tid, ppos, hu, _, hgetp, hm2⟩ := checkedSafeReply hm1 hsafe
        cases hloss1 with
        | mk _ _ hwin1 =>
          have hnd2 := appendNodup (appendNodup hnd hv) hu
          exact ih _ (fuelLt hnd2 hlen) _ hnd2 le_rfl tid ppos hgetp hm2 (hwin1 u hu)

theorem verifiedWin {α : Type*} [LinearOrder α] [Fintype α]
    {tbl : BinTree Fin3State} {wt : BinTree (List ℕ)}
    (hcert : checkTree false tbl tbl wt = true)
    {r : List α} (hnd : r.Nodup) {st : Fin3State} (hm : Matches3 6 5 r st)
    {w : ℕ} (hw : checkFin3Reply 6 5 tbl st w = true) : NormalWin 6 5 r := by
  obtain ⟨u, tid, ppos, hu, hnt, hgetp, hm1⟩ := checkedSafeReply hm hw
  exact NormalWin.step u hu hnt (verifiedLoss hcert (appendNodup hnd hu) hgetp hm1)

theorem verifiedDraw {α : Type*} [LinearOrder α] [Fintype α]
    {tbl : BinTree Fin3State} {wt : BinTree (List ℕ)}
    (hcert : checkTree true tbl tbl wt = true)
    {r : List α} (hnd : r.Nodup) {idx : ℕ} {st : Fin3State}
    (hget : tbl.get? idx = some st) (hm : Matches3 6 5 r st)
    {w : ℕ} (hw : checkFin3Reply 6 5 tbl st w = true) :
    ¬ NormalWin 6 5 r ∧ ¬ NormalLoss 6 5 r := by
  refine ⟨verifiedNotWin hcert hnd hget hm, fun hloss => ?_⟩
  obtain ⟨u, tid, ppos, hu, _, hgetp, hm1⟩ := checkedSafeReply hm hw
  cases hloss with
  | mk _ _ hwin =>
    exact verifiedNotWin hcert (appendNodup hnd hu) hgetp hm1 (hwin u hu)

theorem rootMatches {n : ℕ} (hn : 1 ≤ n) (hb : n ≤ 251) :
    Matches3 6 5 ([] : List (Fin n)) (false, [((0,0), n)]) := by
  have hm := matches3_nil_fin (a := 6) (d := 5) (n := n) (by decide) (by decide) hn
  simpa only [cap1_6_5_zero_zero, Nat.min_eq_left hb] using hm

/-- In Fin n the fifth-smallest card has value 4. Its actual left/right
fiber cardinalities are 4 and n−5; the result is not merely an existential opening. -/
theorem rank5Matches {n : ℕ} (hn : 4 < n) (hb : n ≤ 251) :
    Matches3 6 5 [(⟨4, hn⟩ : Fin n)]
      (stepFin3 6 5 (false, [((0,0), n)]) (0,0) 4 (n-5)) := by
  let v : Fin n := ⟨4, hn⟩
  have hm := rootMatches (n := n) (by omega) hb
  have hv : v ∈ Fiber ([] : List (Fin n)) 0 0 :=
    ⟨by simp, incEnd_nil _, decEnd_nil _⟩
  have hnt : ¬ IsTerminal 6 5 (([] : List (Fin n)) ++ [v]) := by
    rw [isTerminal_append_singleton_iff hm.1, incEnd_nil, decEnd_nil]
    omega
  have hfib : Fiber ([] : List (Fin n)) 0 0 = Set.univ := by
    ext x
    simp [Fiber, incEnd_nil, decEnd_nil]
  have hbl : {u ∈ Fiber ([] : List (Fin n)) 0 0 | u < v} = (↑(Finset.Iio v) : Set (Fin n)) := by
    ext u
    simp [hfib]
  have hab : {u ∈ Fiber ([] : List (Fin n)) 0 0 | v < u} = (↑(Finset.Ioi v) : Set (Fin n)) := by
    ext u
    simp [hfib]
  exact matches3_stepFin3 (by decide : 6 ≤ 9) (by decide : 5 ≤ 5)
    (fg := (0,0)) (bl := 4) (ab := n-5) hm hv hnt
    (by rw [hbl, Set.ncard_coe_finset, Fin.card_Iio] <;> rfl)
    (by rw [hab, Set.ncard_coe_finset, Fin.card_Ioi] <;> simp [v, Nat.sub_sub])

end Normal65Small
end RunGameZ
