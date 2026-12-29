import GeorgesLeft
import GeorgesRight
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.FinCases
namespace ConnectedEdgePartitions.Georges
set_option maxRecDepth 3000
set_option maxHeartbeats 0

def LB (l : Fin 3) (e : ℕ) : Bool :=
  if l = 0 then e == 4 || e == 37 else if l = 1 then e == 22 || e == 40 else true
def RB (r : Fin 3) (e : ℕ) : Bool :=
  if r = 0 then e == 38 || e == 51 else if r = 1 then e == 39 || e == 65 else true

theorem left_mode {x : ℕ → Bool} {t f S : ℕ} (ha : Agree x t f) (h : leftOutcome t f S = true) :
    ∃ l : Fin 3, x 4 = LB l 4 ∧ x 22 = LB l 22 ∧ x 37 = LB l 37 ∧ x 40 = LB l 40 ∧
      (l = 2 → S.testBit 26 = true ∧ S.testBit 11 = true ∧ S.testBit 12 = false ∧ closed [4,40] f S = true) := by
  simp only [leftOutcome,Bool.and_eq_true,Bool.or_eq_true] at h
  rcases h with (h | h) | h
  · refine ⟨0,ha.1 4 (by tauto),ha.2 22 (by tauto),ha.1 37 (by tauto),ha.2 40 (by tauto),?_⟩
    intro h
    exact (by decide : (0 : Fin 3) ≠ 2) h |>.elim
  · refine ⟨1,ha.2 4 (by tauto),ha.1 22 (by tauto),ha.2 37 (by tauto),ha.1 40 (by tauto),?_⟩
    intro h
    exact (by decide : (1 : Fin 3) ≠ 2) h |>.elim
  · have hsubset : ((List.range 50).all fun j => !S.testBit j || ([1,2,3,4,5,6,7,8,9,10,11,25,26,27,28,29,30,31,32,33,34,35] : List ℕ).contains j) = true := by tauto
    have hh := (List.all_eq_true.1 hsubset) 12 (by decide)
    have h12 : S.testBit 12 = false := by simpa using hh
    exact ⟨2,ha.1 4 (by tauto),ha.1 22 (by tauto),ha.1 37 (by tauto),ha.1 40 (by tauto),fun _ => ⟨by tauto,by tauto,h12,by tauto⟩⟩

theorem right_mode {x : ℕ → Bool} {t f S : ℕ} (ha : Agree x t f) (h : rightOutcome t f S = true) :
    ∃ r : Fin 3, x 38 = RB r 38 ∧ x 39 = RB r 39 ∧ x 51 = RB r 51 ∧ x 65 = RB r 65 ∧
      (r = 2 → S.testBit 21 = true ∧ S.testBit 46 = true ∧ S.testBit 12 = false ∧ closed [38,65] f S = true) := by
  simp only [rightOutcome,Bool.and_eq_true,Bool.or_eq_true] at h
  rcases h with (h | h) | h
  · refine ⟨0,ha.1 38 (by tauto),ha.2 39 (by tauto),ha.1 51 (by tauto),ha.2 65 (by tauto),?_⟩
    intro h
    exact (by decide : (0 : Fin 3) ≠ 2) h |>.elim
  · refine ⟨1,ha.2 38 (by tauto),ha.1 39 (by tauto),ha.2 51 (by tauto),ha.1 65 (by tauto),?_⟩
    intro h
    exact (by decide : (1 : Fin 3) ≠ 2) h |>.elim
  · have hsubset : ((List.range 50).all fun j => !S.testBit j || ([14,15,16,17,18,19,20,21,22,23,24,39,40,41,42,43,44,45,46,47,48,49] : List ℕ).contains j) = true := by tauto
    have hh := (List.all_eq_true.1 hsubset) 12 (by decide)
    have h12 : S.testBit 12 = false := by simpa using hh
    exact ⟨2,ha.1 38 (by tauto),ha.1 39 (by tauto),ha.1 51 (by tauto),ha.1 65 (by tauto),fun _ => ⟨by tauto,by tauto,h12,by tauto⟩⟩

-- All 288 concrete outcome/inner-bit configurations, only non-root degrees.
theorem center_check : ∀ (l r : Fin 3) (b33 b34 b35 b36 b41 : Bool),
    (LB l 22).toNat + b35.toNat + (RB r 51).toNat = 2 →
    b34.toNat + b36.toNat + b41.toNat = 2 →
    b33.toNat + b34.toNat + b35.toNat = 2 →
    b36.toNat + (LB l 37).toNat + (RB r 38).toNat = 2 →
    (RB r 39).toNat + (LB l 40).toNat + b41.toNat = 2 →
    (l = 0 ∧ r = 2 ∧ b33 = false ∧ b36 = false) ∨
    (l = 1 ∧ r = 2 ∧ b35 = false ∧ b41 = false) ∨
    (l = 2 ∧ r = 0 ∧ b35 = false ∧ b36 = false) ∨
    (l = 2 ∧ r = 1 ∧ b33 = false ∧ b41 = false) := by
  intro l r b33 b34 b35 b36 b41
  fin_cases l <;> fin_cases r <;> cases b33 <;> cases b34 <;> cases b35 <;> cases b36 <;> cases b41 <;> decide +kernel

theorem union_cut {x : ℕ → Bool} (hc : CutEdge x) (B S f g : ℕ) (ex : List ℕ)
    (hB : closed ex f B = true) (hS : closed ex g S = true)
    (hf : ∀ e < 75, f.testBit e = true → x e = false)
    (hg : ∀ e, g.testBit e = true → x e = false)
    (hex : ∀ e ∈ ex, (B.testBit (eu e) = true ∨ S.testBit (eu e) = true) ∧
                       (B.testBit (ev e) = true ∨ S.testBit (ev e) = true))
    (h0 : B.testBit 0 = true) (h12 : B.testBit 12 = false) (h12S : S.testBit 12 = false) : False := by
  let T := fun j => B.testBit j = true ∨ S.testBit j = true
  obtain ⟨e,he,hxe,hcut⟩ := hc T ⟨0,by decide,Or.inl h0⟩
    ⟨12,by decide,by simp [T,h12,h12S]⟩
  have hne : e ∉ ex := by
    intro h
    obtain ⟨hu,hv⟩ := hex e h
    exact hcut (iff_of_true hu hv)
  by_cases hb : B.testBit (eu e) = B.testBit (ev e)
  · have hs : S.testBit (eu e) ≠ S.testBit (ev e) := by
      intro hs
      exact hcut (by simp only [T,hb,hs])
    have := hg e (closed_spec hS he hne hs)
    simp [hxe] at this
  · have := hf e he (closed_spec hB he hne hb)
    simp [hxe] at this

/-- Fixed cut masks, verified arithmetically; the only excluded edges are both present in the lifted union. -/
theorem fixedA : closed [38,65] 1176825233408 206124879871 = true := by decide +kernel
theorem fixedB : closed [38,65] 2370821947408 206158438401 = true := by decide +kernel
theorem fixedC : closed [4,40] 36893488800254132224 343597391873 = true := by decide +kernel
theorem fixedD : closed [4,40] 2254282304782336 1125625062473729 = true := by decide +kernel

theorem no_hamiltonian {x : ℕ → Bool} (hd : DegTwo x) (hc : CutEdge x) : False := by
  have ha0 : Agree x 0 0 := by simp [Agree]
  obtain ⟨tl,fl,Sl,hal,hl⟩ := check_sound hd hc leftTree 0 0 ha0 checkLeft
  obtain ⟨tr,fr,Sr,har,hr⟩ := check_sound hd hc rightTree 0 0 ha0 checkRight
  obtain ⟨l,h4,h22,h37,h40,hSl⟩ := left_mode hal hl
  obtain ⟨r,h38,h39,h51,h65,hSr⟩ := right_mode har hr
  have h12 := hd 12 (by decide) (by decide)
  have h13 := hd 13 (by decide) (by decide)
  have h36 := hd 36 (by decide) (by decide)
  have h37c := hd 37 (by decide) (by decide)
  have h38c := hd 38 (by decide) (by decide)
  -- Incidence order is from the frozen exact edge list.
  change (x 22).toNat + (x 35).toNat + (x 51).toNat = 2 at h12
  change (x 34).toNat + (x 36).toNat + (x 41).toNat = 2 at h13
  change (x 33).toNat + (x 34).toNat + (x 35).toNat = 2 at h36
  change (x 36).toNat + (x 37).toNat + (x 38).toNat = 2 at h37c
  change (x 39).toNat + (x 40).toNat + (x 41).toNat = 2 at h38c
  rw [h22,h51] at h12
  rw [h37,h38] at h37c
  rw [h39,h40] at h38c
  have cc := center_check l r (x 33) (x 34) (x 35) (x 36) (x 41) h12 h13 h36 h37c h38c
  rcases cc with ⟨hl0,hr2,h33,h36⟩ | ⟨hl1,hr2,h35,h41⟩ | ⟨hl2,hr0,h35,h36⟩ | ⟨hl2,hr1,h33,h41⟩
  · obtain ⟨hs21,hs46,hs12,hSr'⟩ := hSr hr2
    refine union_cut hc 206124879871 Sr 1176825233408 fr [38,65] fixedA hSr' ?_ har.2 ?_ (by decide) (by decide) hs12
    · intro e he75 he
      have hv : ∀ e : Fin 75, (1176825233408 : ℕ).testBit e = true → (e : ℕ) = 22 ∨ (e : ℕ) = 33 ∨ (e : ℕ) = 36 ∨ (e : ℕ) = 40 := by decide +kernel
      have hev := hv ⟨e,he75⟩ he
      rcases hev with rfl|rfl|rfl|rfl
      · simpa [LB,hl0] using h22
      · exact h33
      · exact h36
      · simpa [LB,hl0] using h40
    · intro e he
      simp only [List.mem_cons,List.not_mem_nil,or_false] at he
      rcases he with rfl|rfl
      · exact ⟨.inr hs21,.inl (by decide)⟩
      · exact ⟨.inl (by decide),.inr hs46⟩
  · obtain ⟨hs21,hs46,hs12,hSr'⟩ := hSr hr2
    refine union_cut hc 206158438401 Sr 2370821947408 fr [38,65] fixedB hSr' ?_ har.2 ?_ (by decide) (by decide) hs12
    · intro e he75 he
      have hv : ∀ e : Fin 75, (2370821947408 : ℕ).testBit e = true → (e : ℕ) = 4 ∨ (e : ℕ) = 35 ∨ (e : ℕ) = 37 ∨ (e : ℕ) = 41 := by decide +kernel
      have hev := hv ⟨e,he75⟩ he
      rcases hev with rfl|rfl|rfl|rfl
      · simpa [LB,hl1] using h4
      · exact h35
      · simpa [LB,hl1] using h37
      · exact h41
    · intro e he
      simp only [List.mem_cons,List.not_mem_nil,or_false] at he
      rcases he with rfl|rfl
      · exact ⟨.inr hs21,.inl (by decide)⟩
      · exact ⟨.inl (by decide),.inr hs46⟩
  · obtain ⟨hs26,hs11,hs12,hSl'⟩ := hSl hl2
    refine union_cut hc 343597391873 Sl 36893488800254132224 fl [4,40] fixedC hSl' ?_ hal.2 ?_ (by decide) (by decide) hs12
    · intro e he75 he
      have hv : ∀ e : Fin 75, (36893488800254132224 : ℕ).testBit e = true → (e : ℕ) = 35 ∨ (e : ℕ) = 36 ∨ (e : ℕ) = 39 ∨ (e : ℕ) = 65 := by decide +kernel
      have hev := hv ⟨e,he75⟩ he
      rcases hev with rfl|rfl|rfl|rfl
      · exact h35
      · exact h36
      · simpa [RB,hr0] using h39
      · simpa [RB,hr0] using h65
    · intro e he
      simp only [List.mem_cons,List.not_mem_nil,or_false] at he
      rcases he with rfl|rfl
      · exact ⟨.inl (by decide),.inr hs26⟩
      · exact ⟨.inr hs11,.inl (by decide)⟩
  · obtain ⟨hs26,hs11,hs12,hSl'⟩ := hSl hl2
    refine union_cut hc 1125625062473729 Sl 2254282304782336 fl [4,40] fixedD hSl' ?_ hal.2 ?_ (by decide) (by decide) hs12
    · intro e he75 he
      have hv : ∀ e : Fin 75, (2254282304782336 : ℕ).testBit e = true → (e : ℕ) = 33 ∨ (e : ℕ) = 38 ∨ (e : ℕ) = 41 ∨ (e : ℕ) = 51 := by decide +kernel
      have hev := hv ⟨e,he75⟩ he
      rcases hev with rfl|rfl|rfl|rfl
      · exact h33
      · simpa [RB,hr1] using h38
      · exact h41
      · simpa [RB,hr1] using h51
    · intro e he
      simp only [List.mem_cons,List.not_mem_nil,or_false] at he
      rcases he with rfl|rfl
      · exact ⟨.inl (by decide),.inr hs26⟩
      · exact ⟨.inr hs11,.inl (by decide)⟩

#print axioms center_check
#print axioms union_cut
#print axioms no_hamiltonian
end ConnectedEdgePartitions.Georges

