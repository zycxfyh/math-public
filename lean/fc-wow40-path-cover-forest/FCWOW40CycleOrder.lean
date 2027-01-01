/- Ordered cycle blocks supply actual disjoint paths and the full cycle
   saving. The conventional block-cut tree is a separate source of the
   ordered overlap hypothesis; no block classifier is assumed. -/
import FCWOW40CyclePaths
import FCWOW40PathFamily

namespace FCWOW40CycleOrder
open SimpleGraph Finset FCWOW40Ambient FCWOW40CyclePaths FCWOW40PathFamily
open scoped BigOperators
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {k : Nat}

def rootedSupport (a : Fin (k+1) → V) (q : ∀ i, G.Walk (a i) (a i))
    (i : Fin (k+1)) : Finset V :=
  if i=0 then (q i).support.toFinset else (q i).support.toFinset.erase (a i)

theorem rooted_support_subset (a : Fin (k+1) → V)
    (q : ∀ i, G.Walk (a i) (a i)) (i : Fin (k+1)) :
    rootedSupport a q i ⊆ (q i).support.toFinset := by
  intro z hz
  by_cases hi : i=0
  · simpa [rootedSupport,hi] using hz
  · exact (mem_erase.mp (by simpa [rootedSupport,hi] using hz)).2

theorem rooted_support_path (a : Fin (k+1) → V)
    (q : ∀ i, G.Walk (a i) (a i)) (hc : ∀ i, (q i).IsCycle)
    (i : Fin (k+1)) :
    ∃ (u v : V) (p : G.Walk u v), p.IsPath ∧ rootedSupport a q i = p.support.toFinset := by
  by_cases hi : i=0
  · exact ⟨_,_,(q i).tail,(hc i).isPath_tail,by
      simpa [rootedSupport,hi] using cycle_root_support (q i) (hc i)⟩
  · exact ⟨_,_,(q i).tail.dropLast,(hc i).isPath_tail.dropLast,by
      simpa [rootedSupport,hi] using (cycle_omit_support (q i) (hc i)).symm⟩

/-- In root-first order every shared vertex of an earlier and later
    cycle must be the later anchor. Removing that anchor yields disjoint
    selected paths, including the uncut root cycle support. -/
theorem rooted_support_disjoint (a : Fin (k+1) → V)
    (q : ∀ i, G.Walk (a i) (a i))
    (hinter : ∀ i j, i<j → ∀ z ∈ (q i).support, z ∈ (q j).support → z=a j) :
    ∀ i j, i≠j → Disjoint (rootedSupport a q i) (rootedSupport a q j) := by
  have hf : ∀ i j, i<j → Disjoint (rootedSupport a q i) (rootedSupport a q j) := by
    intro i j hlt
    have hj0 : j≠0 := by
      intro he
      have hv : i.val<j.val := hlt
      rw [he] at hv
      exact (Nat.not_lt_zero _) hv
    apply Finset.disjoint_left.mpr
    intro z hi hj
    have hzi := List.mem_toFinset.mp (rooted_support_subset a q i hi)
    have hzj := List.mem_toFinset.mp (rooted_support_subset a q j hj)
    have he := hinter i j hlt z hzi hzj
    have hj' : z ∈ (q j).support.toFinset.erase (a j) := by
      simpa only [rootedSupport,if_neg hj0] using hj
    have hne : z≠a j := (mem_erase.mp hj').1
    exact hne he
  intro i j hij
  rcases lt_or_gt_of_ne hij with h|h
  · exact hf i j h
  · exact (hf j i h).symm

def evenIndices (a : Fin (k+1) → V) (q : ∀ i, G.Walk (a i) (a i)) : Finset (Fin (k+1)) :=
  univ.filter (fun i => (q i).length % 2 = 0)

def oddIndices (a : Fin (k+1) → V) (q : ∀ i, G.Walk (a i) (a i)) : Finset (Fin (k+1)) :=
  univ.filter (fun i => (q i).length % 2 ≠ 0)

variable [Fintype V]

/-- The path cover saving required by the general even-cycle certificate is
    derived from the actual ordered walks, not a supplied numerical claim. -/
theorem rooted_cycle_path_cover_saving (a : Fin (k+1) → V)
    (q : ∀ i, G.Walk (a i) (a i)) (hc : ∀ i, (q i).IsCycle)
    (hinter : ∀ i j, i<j → ∀ z ∈ (q i).support, z ∈ (q j).support → z=a j) :
    ∃ P : Finset (Finset V), IsPathCoverLiteral G P ∧
      P.card+2*(evenIndices a q).card+(oddIndices a q).card+1 ≤ Fintype.card V := by
  obtain ⟨P,hP,hsize⟩ := complete_disjoint_paths G (rootedSupport a q)
    (rooted_support_disjoint a q hinter) (rooted_support_path a q hc)
  have hlocal : ∀ i : Fin (k+1),
      2+(if (q i).length % 2=0 then 1 else 0)+(if i=0 then 1 else 0) ≤
        (rootedSupport a q i).card := by
    intro i
    have hmin := (hc i).three_le_length
    have hcard : (rootedSupport a q i).card =
        (if i=0 then (q i).length else (q i).length-1) := by
      by_cases hi : i=0
      · simpa only [rootedSupport,if_pos hi] using cycle_support_card (q i) (hc i)
      · simpa only [rootedSupport,if_neg hi] using cycle_omit_card (q i) (hc i)
    rw [hcard]
    by_cases hi : i=0 <;> by_cases he : (q i).length % 2=0
    · simp only [if_pos hi,if_pos he]
      omega
    · simp only [if_pos hi,if_neg he]
      omega
    · simp only [if_neg hi,if_pos he]
      omega
    · simp only [if_neg hi,if_neg he]
      omega
  have hsum := Finset.sum_le_sum (s := (univ : Finset (Fin (k+1))))
    (fun i _ => hlocal i)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib] at hsum
  have hE : (∑ i : Fin (k+1), if (q i).length % 2=0 then (1:Nat) else 0) =
      (evenIndices a q).card := by
    rw [← Finset.sum_filter]
    simp [evenIndices]
  have hR : (∑ i : Fin (k+1), if i=0 then (1:Nat) else 0)=1 := by
    rw [← Finset.sum_filter]
    have hs : (univ : Finset (Fin (k+1))).filter (fun i => i=0) = {0} := by
      ext i
      simp
    rw [hs]
    simp
  have hEO : (evenIndices a q).card+(oddIndices a q).card=Fintype.card (Fin (k+1)) := by
    simpa [evenIndices,oddIndices] using
      (Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin (k+1))))
        (fun i => (q i).length % 2=0))
  have hconst : (∑ _ : Fin (k+1), (2:Nat)) = 2*Fintype.card (Fin (k+1)) := by
    simp [Nat.mul_comm]
  rw [hE,hR,hconst] at hsum
  exact ⟨P,hP,by omega⟩

end FCWOW40CycleOrder
