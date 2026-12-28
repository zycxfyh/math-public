import LovaszFourSmallGeneral
import Mathlib.Tactic.FinCases

namespace LovaszMin.FiveAllRootBound
open FourSmallGeneral

/-- The ten independent upper-triangle bits, in lexicographic edge order. -/
def upper (a01 a02 a03 a04 a12 a13 a14 a23 a24 a34 : Bool)
    (u v : Fin 5) : Bool :=
  match u.val,v.val with
  | 0,1 => a01
  | 0,2 => a02
  | 0,3 => a03
  | 0,4 => a04
  | 1,2 => a12
  | 1,3 => a13
  | 1,4 => a14
  | 2,3 => a23
  | 2,4 => a24
  | 3,4 => a34
  | _,_ => false

def board (a01 a02 a03 a04 a12 a13 a14 a23 a24 a34 : Bool) : Graph 5 where
  adj u v := if u.val < v.val then
    upper a01 a02 a03 a04 a12 a13 a14 a23 a24 a34 u v
    else upper a01 a02 a03 a04 a12 a13 a14 a23 a24 a34 v u
  symm u v := by
    by_cases h : u.val < v.val
    · have hn : ¬ v.val < u.val := by omega
      simp [h,hn]
    · by_cases hk : v.val < u.val
      · simp [h,hk]
      · have he : u=v := Fin.ext (by omega)
        subst v
        rfl
  loopless u := by
    fin_cases u <;> rfl

theorem board_reconstruct (g : Graph 5) :
    board (g.adj 0 1) (g.adj 0 2) (g.adj 0 3) (g.adj 0 4)
      (g.adj 1 2) (g.adj 1 3) (g.adj 1 4) (g.adj 2 3)
      (g.adj 2 4) (g.adj 3 4) = g := by
  apply graph_ext
  intro u v
  fin_cases u <;> fin_cases v <;>
    first | rfl | exact (g.loopless _).symm | exact g.symm _ _

def hc (g : Graph 5) : Nat := (List.finRange 5).countP fun v => decide (3 ≤ degree g v)

theorem hc_eq (g : Graph 5) : hc g = (High g).card := by
  classical
  have hu : (List.finRange 5).toFinset = (Finset.univ : Finset (Fin 5)) := by
    ext v
    simp
  have h := (finRange_nodup 5).card_eq_countP (P := fun v => 3 ≤ degree g v)
  rw [hu] at h
  simpa [hc,High] using h.symm

/-- An edge avoiding test is required for every *feasible* singleton
deletion. This gate is stronger than the original four selected tests. -/
def gate (g : Graph 5) : Bool :=
  if hc g ≤ 1 then true else
    (List.finRange 5).any fun a =>
      (List.finRange 5).any fun b =>
        g.adj a b &&
        (List.finRange 5).all fun r =>
          (!(perfectB g (some r))) || perfectB (removeEdge g a b) (some r)

theorem gate_sound {t : Nat} (g : Graph 5)
    (ds : Fin t → Option (Fin 5))
    (ha : AdmissibleT g ds) (hm : MinimalT g ds)
    (hcheck : gate g=true) : (High g).card ≤ 1 := by
  classical
  by_contra hn
  have hcount : ¬hc g ≤ 1 := by rwa [hc_eq]
  rw [gate,if_neg hcount] at hcheck
  obtain ⟨a,_,ha'⟩ := List.any_eq_true.mp hcheck
  obtain ⟨b,_,hb'⟩ := List.any_eq_true.mp ha'
  simp only [Bool.and_eq_true] at hb'
  obtain ⟨he,hall⟩ := hb'
  obtain ⟨i,hi⟩ := hm a b he
  cases hd : ds i with
  | none =>
    have hp : Perfect g none := hd ▸ ha i
    have hh := matching_none_even hp
    omega
  | some r =>
    have hp : Perfect g (some r) := hd ▸ ha i
    have hp' := (perfectB_iff g (some r)).mpr hp
    have hm' := (List.all_eq_true.mp hall) r (List.mem_finRange r)
    rw [hp'] at hm'
    have havoid : Perfect (removeEdge g a b) (some r) :=
      (perfectB_iff _ _).mp (by simpa using hm')
    exact hi (hd.symm ▸ havoid)

set_option maxHeartbeats 0 in
theorem check0000 : ∀ (a12 a13 a14 a23 a24 a34 : Bool),
    gate (board false false false false a12 a13 a14 a23 a24 a34) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem check0001 : ∀ (a12 a13 a14 a23 a24 a34 : Bool),
    gate (board false false false true a12 a13 a14 a23 a24 a34) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem check0010 : ∀ (a12 a13 a14 a23 a24 a34 : Bool),
    gate (board false false true false a12 a13 a14 a23 a24 a34) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem check0011 : ∀ (a12 a13 a14 a23 a24 a34 : Bool),
    gate (board false false true true a12 a13 a14 a23 a24 a34) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem check0100 : ∀ (a12 a13 a14 a23 a24 a34 : Bool),
    gate (board false true false false a12 a13 a14 a23 a24 a34) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem check0101 : ∀ (a12 a13 a14 a23 a24 a34 : Bool),
    gate (board false true false true a12 a13 a14 a23 a24 a34) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem check0110 : ∀ (a12 a13 a14 a23 a24 a34 : Bool),
    gate (board false true true false a12 a13 a14 a23 a24 a34) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem check0111 : ∀ (a12 a13 a14 a23 a24 a34 : Bool),
    gate (board false true true true a12 a13 a14 a23 a24 a34) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem check1000 : ∀ (a12 a13 a14 a23 a24 a34 : Bool),
    gate (board true false false false a12 a13 a14 a23 a24 a34) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem check1001 : ∀ (a12 a13 a14 a23 a24 a34 : Bool),
    gate (board true false false true a12 a13 a14 a23 a24 a34) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem check1010 : ∀ (a12 a13 a14 a23 a24 a34 : Bool),
    gate (board true false true false a12 a13 a14 a23 a24 a34) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem check1011 : ∀ (a12 a13 a14 a23 a24 a34 : Bool),
    gate (board true false true true a12 a13 a14 a23 a24 a34) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem check1100 : ∀ (a12 a13 a14 a23 a24 a34 : Bool),
    gate (board true true false false a12 a13 a14 a23 a24 a34) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem check1101 : ∀ (a12 a13 a14 a23 a24 a34 : Bool),
    gate (board true true false true a12 a13 a14 a23 a24 a34) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem check1110 : ∀ (a12 a13 a14 a23 a24 a34 : Bool),
    gate (board true true true false a12 a13 a14 a23 a24 a34) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem check1111 : ∀ (a12 a13 a14 a23 a24 a34 : Bool),
    gate (board true true true true a12 a13 a14 a23 a24 a34) = true := by decide +kernel

theorem board_gate (a01 a02 a03 a04 a12 a13 a14 a23 a24 a34 : Bool) :
    gate (board a01 a02 a03 a04 a12 a13 a14 a23 a24 a34) = true := by
  cases a01 <;> cases a02 <;> cases a03 <;> cases a04
  · exact check0000 a12 a13 a14 a23 a24 a34
  · exact check0001 a12 a13 a14 a23 a24 a34
  · exact check0010 a12 a13 a14 a23 a24 a34
  · exact check0011 a12 a13 a14 a23 a24 a34
  · exact check0100 a12 a13 a14 a23 a24 a34
  · exact check0101 a12 a13 a14 a23 a24 a34
  · exact check0110 a12 a13 a14 a23 a24 a34
  · exact check0111 a12 a13 a14 a23 a24 a34
  · exact check1000 a12 a13 a14 a23 a24 a34
  · exact check1001 a12 a13 a14 a23 a24 a34
  · exact check1010 a12 a13 a14 a23 a24 a34
  · exact check1011 a12 a13 a14 a23 a24 a34
  · exact check1100 a12 a13 a14 a23 a24 a34
  · exact check1101 a12 a13 a14 a23 a24 a34
  · exact check1110 a12 a13 a14 a23 a24 a34
  · exact check1111 a12 a13 a14 a23 a24 a34

/-- On five vertices, every edge-minimal feasible family of singleton
deletions, of ANY finite number, has at most one high-degree vertex. -/
theorem five_any_tests_high_at_most_one {t : Nat}
    (g : Graph 5) (ds : Fin t → Option (Fin 5))
    (ha : AdmissibleT g ds) (hm : MinimalT g ds) : (High g).card ≤ 1 := by
  apply gate_sound g ds ha hm
  rw [←board_reconstruct g]
  apply board_gate

#print axioms five_any_tests_high_at_most_one
end LovaszMin.FiveAllRootBound
