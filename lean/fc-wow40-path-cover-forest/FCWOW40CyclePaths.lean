/- Actual cycle walks yield root and nonroot paths with exact support.
   Existing native graph definitions; no new graph representation. -/
import FCWOW40Ambient

namespace FCWOW40CyclePaths
open SimpleGraph Finset
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}

theorem cycle_root_support {v : V} (q : G.Walk v v) (hq : q.IsCycle) :
    q.support.toFinset = q.tail.support.toFinset := by
  rw [← Walk.cons_support_tail hq.not_nil]
  ext z
  simp only [List.mem_toFinset,List.mem_cons]
  constructor
  · rintro (rfl|hz)
    · exact q.tail.end_mem_support
    · exact hz
  · exact Or.inr

theorem cycle_omit_support {v : V} (q : G.Walk v v) (hq : q.IsCycle) :
    q.tail.dropLast.support.toFinset = q.support.toFinset.erase v := by
  have hp := hq.isPath_tail
  have hm := hq.three_le_length
  have ht : ¬ q.tail.Nil := by
    intro hn
    have hl := hn.length_eq_zero
    rw [Walk.length_tail] at hl
    omega
  have hs := Walk.support_dropLast_concat ht
  have hn := hp.support_nodup
  rw [← hs] at hn
  have hv : v ∉ q.tail.dropLast.support := by
    intro hv
    exact (List.nodup_append.mp hn).2.2 v hv v (by simp) rfl
  rw [cycle_root_support q hq]
  ext z
  simp only [Finset.mem_erase,List.mem_toFinset]
  rw [← hs]
  simp only [List.mem_append,List.mem_singleton]
  constructor
  · intro hz
    exact ⟨fun he => hv (he ▸ hz),Or.inl hz⟩
  · rintro ⟨hne,hz|he⟩
    · exact hz
    · exact (hne he).elim

theorem cycle_support_card {v : V} (q : G.Walk v v) (hq : q.IsCycle) :
    q.support.toFinset.card = q.length := by
  rw [cycle_root_support q hq,List.toFinset_card_of_nodup hq.isPath_tail.support_nodup,
    Walk.length_support,Walk.length_tail_add_one hq.not_nil]

theorem cycle_omit_card {v : V} (q : G.Walk v v) (hq : q.IsCycle) :
    (q.support.toFinset.erase v).card = q.length-1 := by
  rw [Finset.card_erase_of_mem (List.mem_toFinset.mpr q.end_mem_support),cycle_support_card q hq]

end FCWOW40CyclePaths
