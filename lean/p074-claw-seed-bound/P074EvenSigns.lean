/- P074 even-cycle boundary signs. UNCOMPILED. This lemma does not
   assume group connectivity, and is independent of the actual graph geometry. -/
import P074FlowBoundary
import Mathlib.Data.Finset.Range
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega
namespace P074
open Finset
open scoped Classical

def prefixSign (F : Finset ℕ) (k : ℕ) : Three :=
  if ((Finset.range k ∩ F).card)%2=0 then 1 else -1

theorem prefixSign_nonzero (F : Finset ℕ) (k : ℕ) : prefixSign F k≠0 := by
  unfold prefixSign
  split <;> decide +kernel

theorem prefixSign_zero (F : Finset ℕ) : prefixSign F 0=1 := by
  simp [prefixSign]

theorem prefixSign_end (F : Finset ℕ) (n : ℕ) (hF : F⊆Finset.range n)
    (he : F.card%2=0) : prefixSign F n=1 := by
  unfold prefixSign
  rw [Finset.inter_eq_right.mpr hF,he]
  simp

theorem prefixSign_next (F : Finset ℕ) (k : ℕ) :
    prefixSign F (k+1)=if k∈F then -prefixSign F k else prefixSign F k := by
  by_cases hk:k∈F
  · have heq : Finset.range (k+1) ∩ F = insert k (Finset.range k ∩ F) := by
      ext v
      by_cases hv:v=k
      · subst v; simp [Finset.range_add_one,hk]
      · simp [Finset.range_add_one,hv]
    have hnot : k∉Finset.range k ∩ F := by simp
    rw [if_pos hk]
    unfold prefixSign
    rw [heq,Finset.card_insert_of_notMem hnot]
    by_cases hp:((Finset.range k ∩ F).card)%2=0
    · have hp' : ((Finset.range k ∩ F).card+1)%2≠0 := by omega
      simp [hp,hp']
    · have hp' : ((Finset.range k ∩ F).card+1)%2=0 := by omega
      simp [hp,hp']
  · have heq : Finset.range (k+1) ∩ F = Finset.range k ∩ F := by
      ext v
      by_cases hv:v=k
      · subst v; simp [Finset.range_add_one,hk]
      · simp [Finset.range_add_one,hv]
    simp [prefixSign,heq,hk]

def predCyclic {n : ℕ} (hn : 0<n) (i : Fin n) : Fin n :=
  ⟨if i.val=0 then n-1 else i.val-1,by
    have hi := i.isLt
    split <;> omega⟩

theorem predCyclic_add_one {n : ℕ} (hn : 0<n) (i : Fin n) :
    (predCyclic hn i).val+1 = if i.val=0 then n else i.val := by
  change (if i.val=0 then n-1 else i.val-1)+1 = _
  by_cases hi:i.val=0 <;> simp [hi] <;> omega

/-- For any flip set of even cardinal, with all zero boundaries selected
and at most one nonzero boundary selected, obtain actual nonzero signs. -/
theorem signs_of_flipset (n : ℕ) (hn : 0<n) (β : Fin n → Three)
    (F : Finset ℕ) (hF : F⊆Finset.range n) (hEven : F.card%2=0)
    (hzero : ∀ i,β i=0 → i.val∈F)
    (hunique : ∀ i j : Fin n,i.val∈F → j.val∈F →
       β i≠0 → β j≠0 → i=j) :
    ∃ s : Fin n → Three,(∀ i,s i≠0) ∧
      ∀ i,β i≠s i-s (predCyclic hn i) := by
  have hsmall : ∀ b q : Three,q≠0 →
      ∃ a : Three,a≠0 ∧ b≠ -(a*q)-(a*q) := by decide +kernel
  have hsmall2 : ∀ z : Three,z≠0 → -z-z≠0 := by decide +kernel
  have hα : ∃ α : Three,α≠0 ∧ ∀ i : Fin n,i.val∈F → β i≠0 →
      β i≠ -(α*prefixSign F i.val)-(α*prefixSign F i.val) := by
    by_cases hex:∃ j : Fin n,j.val∈F ∧ β j≠0
    · obtain ⟨j,hj,hjn⟩ := hex
      obtain ⟨a,ha,hab⟩ := hsmall (β j) (prefixSign F j.val)
        (prefixSign_nonzero F j.val)
      refine ⟨a,ha,?_⟩
      intro i hi hin
      have he := hunique i j hi hj hin hjn
      subst i
      exact hab
    · refine ⟨1,one_ne_zero,?_⟩
      intro i hi hin
      exact (hex ⟨i,hi,hin⟩).elim
  obtain ⟨α,hα0,hαb⟩ := hα
  let s : Fin n → Three := fun i=>α*prefixSign F (i.val+1)
  have hprev : ∀ i,s (predCyclic hn i)=α*prefixSign F i.val := by
    intro i
    change α*prefixSign F ((predCyclic hn i).val+1)=_
    rw [predCyclic_add_one]
    by_cases hi:i.val=0
    · simp [hi,prefixSign_end F n hF hEven,prefixSign_zero]
    · simp [hi]
  refine ⟨s,fun i=>mul_ne_zero hα0 (prefixSign_nonzero F (i.val+1)),?_⟩
  intro i
  rw [hprev i]
  change β i≠α*prefixSign F (i.val+1)-α*prefixSign F i.val
  rw [prefixSign_next]
  by_cases hf:i.val∈F
  · rw [if_pos hf,mul_neg]
    by_cases hz:β i=0
    · rw [hz]
      exact Ne.symm (hsmall2 _ (mul_ne_zero hα0 (prefixSign_nonzero F i.val)))
    · exact hαb i hf hz
  · rw [if_neg hf,sub_self]
    exact fun h=>hf (hzero i h)

/-- Actual even cyclic signs realizing arbitrary spoke boundaries. -/
theorem even_cycle_signs (n : ℕ) (hn : 0<n) (heven : n%2=0)
    (β : Fin n → Three) :
    ∃ s : Fin n → Three,(∀ i,s i≠0) ∧
      ∀ i,β i≠s i-s (predCyclic hn i) := by
  let Z := (Finset.range n).filter (fun k=>∀ h:k<n,β ⟨k,h⟩=0)
  have hZsub : Z⊆Finset.range n := Finset.filter_subset _ _
  have hZmem : ∀ i : Fin n,i.val∈Z ↔ β i=0 := by
    intro i
    constructor
    · intro hi
      exact (Finset.mem_filter.mp hi).2 i.isLt
    · intro hi
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr i.isLt,?_⟩
      intro h
      have hEq : (⟨i.val,h⟩ : Fin n)=i := Fin.ext rfl
      rwa [hEq]
  by_cases hz:Z.card%2=0
  · apply signs_of_flipset n hn β Z hZsub hz
    · exact fun i hi=>(hZmem i).mpr hi
    · intro i j hi hj hin hjn
      exact (hin ((hZmem i).mp hi)).elim
  · have hex : ∃ j : Fin n,β j≠0 := by
      by_contra! hnone
      have hEq : Z=Finset.range n := by
        ext k
        constructor
        · intro hk; exact hZsub hk
        · intro hk
          exact Finset.mem_filter.mpr ⟨hk,fun h=>hnone ⟨k,h⟩⟩
      exact hz (by rw [hEq,Finset.card_range,heven])
    obtain ⟨j,hj⟩ := hex
    have hjnot : j.val∉Z := fun h=>hj ((hZmem j).mp h)
    let F := insert j.val Z
    have hFsub : F⊆Finset.range n := Finset.insert_subset
      (Finset.mem_range.mpr j.isLt) hZsub
    have hFEven : F.card%2=0 := by
      change (insert j.val Z).card%2=0
      rw [Finset.card_insert_of_notMem hjnot]
      omega
    apply signs_of_flipset n hn β F hFsub hFEven
    · intro i hi
      exact Finset.mem_insert.mpr (Or.inr ((hZmem i).mpr hi))
    · intro i l hi hl hin hln
      have hij : i.val=j.val := (Finset.mem_insert.mp hi).resolve_right
        (fun h=>hin ((hZmem i).mp h))
      have hlj : l.val=j.val := (Finset.mem_insert.mp hl).resolve_right
        (fun h=>hln ((hZmem l).mp h))
      exact Fin.ext (hij.trans hlj.symm)

/-- The odd zero-count case in an even rim, with one nonzero β. -/
theorem even_four_control :
    ∃ s : Fin 4 → Three,(∀ i,s i≠0) ∧
      ∀ i,(if i=1 then (1:Three) else 0)≠s i-s (predCyclic (by decide) i) := by
  exact even_cycle_signs 4 (by decide) (by decide) (fun i=>if i=1 then 1 else 0)

/-- Dropping the even-order requirement is false for three zero boundaries. -/
theorem odd_three_negative :
    ¬ ∃ s : Fin 3 → Three,(∀ i,s i≠0) ∧
      ∀ i,(0:Three)≠s i-s (predCyclic (by decide) i) := by
  decide +kernel

#print axioms prefixSign_next
#print axioms signs_of_flipset
#print axioms even_cycle_signs
#print axioms even_four_control
#print axioms odd_three_negative
end P074
