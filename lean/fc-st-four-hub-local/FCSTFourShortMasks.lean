/- STATIC next scope. One-neighborhood finite characterizations for
   short revised-ST paths, then a structural two-hub proof for arbitrary
   external label type. No enumeration of combinations of many hubs. -/
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Card

namespace FCSTFour

def Separated {n : Nat} (A : Finset (Fin (n+1))) : Prop :=
  ∀ i : Fin n, ¬ (i.castSucc∈A ∧ i.succ∈A)
instance {n : Nat} (A : Finset (Fin (n+1))) : Decidable (Separated A) := by
  unfold Separated
  infer_instance

def Admissible {n : Nat} (A : Finset (Fin (n+1))) : Prop :=
  3≤A.card ∧ Separated A
instance {n : Nat} (A : Finset (Fin (n+1))) : Decidable (Admissible A) := by
  unfold Admissible
  infer_instance

theorem no_mask1 : ∀ A : Finset (Fin 1), ¬ Admissible A := by decide +kernel
theorem no_mask2 : ∀ A : Finset (Fin 2), ¬ Admissible A := by decide +kernel
theorem no_mask3 : ∀ A : Finset (Fin 3), ¬ Admissible A := by decide +kernel
theorem no_mask4 : ∀ A : Finset (Fin 4), ¬ Admissible A := by decide +kernel
theorem mask5_omits_one : ∀ A : Finset (Fin 5), Admissible A → 1∉A := by decide +kernel

/-- The original revised-ST hypotheses cannot hold on 1..5 positions
    if all external neighborhoods avoid adjacent positions. -/
theorem no_short_cover {T : Type*} {n : Nat} (hn : n≤4)
    (m : T → Finset (Fin (n+1))) (hm : ∀ t, Admissible (m t))
    (cover : ∀ i, ∃ t, i∈m t) : False := by
  have hcase : n=0 ∨ n=1 ∨ n=2 ∨ n=3 ∨ n=4 := by omega
  rcases hcase with rfl|rfl|rfl|rfl|rfl
  · obtain ⟨t,_⟩ := cover 0
    exact no_mask1 (m t) (hm t)
  · obtain ⟨t,_⟩ := cover 0
    exact no_mask2 (m t) (hm t)
  · obtain ⟨t,_⟩ := cover 0
    exact no_mask3 (m t) (hm t)
  · obtain ⟨t,_⟩ := cover 0
    exact no_mask4 (m t) (hm t)
  · obtain ⟨t,ht⟩ := cover 1
    exact mask5_omits_one (m t) (hm t) ht

theorem mask6_one : ∀ A : Finset (Fin 6), Admissible A → 1∈A →
    3∈A ∧ 0∉A := by decide +kernel
theorem mask6_four : ∀ A : Finset (Fin 6), Admissible A → 4∈A →
    0∈A ∧ 2∈A := by decide +kernel

def oddTriple : Finset (Fin 7) := {1,3,5}
theorem mask7_two : ∀ A : Finset (Fin 7), Admissible A → 2∈A →
    0∈A ∨ 4∈A ∨ 6∈A := by decide +kernel
theorem mask7_one : ∀ A : Finset (Fin 7), Admissible A → 1∈A → A≠oddTriple →
    6∈A := by decide +kernel
theorem mask7_five : ∀ A : Finset (Fin 7), Admissible A → 5∈A → A≠oddTriple →
    0∈A ∧ 1∉A := by decide +kernel

/-- Two disjoint ordered adjacent pairs carrying the same two distinct
    external labels. No condition that other positions use these hubs. -/
def HasPair {T : Type*} {n : Nat} (m : T → Finset (Fin (n+1))) : Prop :=
  ∃ A B : T, A≠B ∧ ∃ i j : Fin n, i.val+1<j.val ∧
      i.castSucc∈m A ∧ i.succ∈m B ∧ j.castSucc∈m A ∧ j.succ∈m B

theorem short6_pair {T : Type*} (m : T → Finset (Fin 6))
    (hm : ∀ t, Admissible (m t)) (cover : ∀ i, ∃ t, i∈m t) :
    HasPair m := by
  obtain ⟨X,hX⟩ := cover 1
  obtain ⟨Y,hY⟩ := cover 4
  obtain ⟨x3,x0⟩ := mask6_one (m X) (hm X) hX
  obtain ⟨y0,y2⟩ := mask6_four (m Y) (hm Y) hY
  have hne : Y≠X := fun h => x0 (h ▸ y0)
  exact ⟨Y,X,hne,0,2,by decide,y0,hX,y2,x3⟩

theorem short7_pair {T : Type*} (m : T → Finset (Fin 7))
    (hm : ∀ t, Admissible (m t)) (cover : ∀ i, ∃ t, i∈m t) :
    HasPair m := by
  classical
  by_cases hB : ∃ B : T, m B=oddTriple
  · obtain ⟨B,hb⟩ := hB
    obtain ⟨A,ha⟩ := cover 2
    have hne : A≠B := by
      intro h
      subst A
      rw [hb] at ha
      exact (by decide : (2 : Fin 7)∉oddTriple) ha
    have b1 : (1 : Fin 7)∈m B := by rw [hb]; decide
    have b3 : (3 : Fin 7)∈m B := by rw [hb]; decide
    have b5 : (5 : Fin 7)∈m B := by rw [hb]; decide
    rcases mask7_two (m A) (hm A) ha with h0|h4|h6
    · exact ⟨A,B,hne,0,2,by decide,h0,b1,ha,b3⟩
    · exact ⟨A,B,hne,2,4,by decide,ha,b3,h4,b5⟩
    · exact ⟨B,A,hne.symm,1,5,by decide,b1,ha,b5,h6⟩
  · obtain ⟨X,hX⟩ := cover 1
    obtain ⟨Y,hY⟩ := cover 5
    have hx : m X≠oddTriple := fun h => hB ⟨X,h⟩
    have hy : m Y≠oddTriple := fun h => hB ⟨Y,h⟩
    have x6 := mask7_one (m X) (hm X) hX hx
    obtain ⟨y0,y1⟩ := mask7_five (m Y) (hm Y) hY hy
    have hne : Y≠X := fun h => y1 (h.symm ▸ hX)
    exact ⟨Y,X,hne,0,5,by decide,y0,hX,hY,x6⟩

/-- Weaker degree-two hypothesis really does not force this pair
    pattern. It does not say there is no different detour. -/
def twoMask (t : Fin 3) : Finset (Fin 6) :=
  if t=0 then {0,2} else if t=1 then {1,4} else {3,5}

theorem twoMask_cover : ∀ i, ∃ t, i∈twoMask t := by decide +kernel
theorem twoMask_degree : ∀ t, (twoMask t).card=2 ∧ Separated (twoMask t) :=
  by decide +kernel
theorem twoMask_noPair : ¬ HasPair twoMask := by
  unfold HasPair
  decide +kernel

#print axioms no_short_cover
#print axioms short6_pair
#print axioms short7_pair
#print axioms twoMask_cover
#print axioms twoMask_degree
#print axioms twoMask_noPair

end FCSTFour
