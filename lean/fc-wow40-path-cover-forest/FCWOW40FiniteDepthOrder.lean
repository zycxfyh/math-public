/- Order a finite index set by natural depth; use Lean's existing stable
   mergeSort correctness (no new linear order or sort implementation). -/
import FCWOW40RootAnchor

namespace FCWOW40FiniteDepthOrder

theorem finite_depth_order {n : Nat} (d : Fin n → Nat) :
    ∃ f : Fin n → Fin n, Function.Bijective f ∧
      ∀ i j, i<j → d (f i)≤d (f j) := by
  let le : Fin n → Fin n → Bool := fun a b => decide (d a≤d b)
  let s := (List.finRange n).mergeSort le
  have hp := List.mergeSort_perm (List.finRange n) le
  have hl : s.length=n := by simp [s]
  have htr : ∀ a b c, le a b → le b c → le a c := by
    intro a b c hab hbc
    exact decide_eq_true (le_trans (of_decide_eq_true hab) (of_decide_eq_true hbc))
  have htotal : ∀ a b, le a b || le b a := by
    intro a b
    rcases le_total (d a) (d b) with h|h
    · simp [le,h]
    · simp [le,h]
  have hpair : s.Pairwise (fun a b => le a b) :=
    List.pairwise_mergeSort (le:=le) htr htotal (List.finRange n)
  have hnd0 : (List.finRange n).Nodup := by
    apply List.nodup_iff_eq_of_getElem_eq.mpr
    intro i j hi hj he
    rw [List.getElem_finRange,List.getElem_finRange] at he
    exact congrArg Fin.val he
  have hnd : s.Nodup := (hp.nodup_iff).mpr hnd0
  let f : Fin n → Fin n := fun i => s[i.val]'(by rw [hl]; exact i.isLt)
  have hf : Function.Injective f := by
    intro i j he
    apply Fin.ext
    exact hnd.eq_of_getElem_eq (by rw [hl]; exact i.isLt)
      (by rw [hl]; exact j.isLt) he
  have hsur : Function.Surjective f := by
    intro a
    have hm : a∈s := (List.mem_mergeSort).mpr (List.mem_finRange a)
    obtain ⟨i,hi,he⟩ := List.getElem_of_mem hm
    refine ⟨⟨i,hl ▸ hi⟩,?_⟩
    exact he
  refine ⟨f,⟨hf,hsur⟩,?_⟩
  intro i j hij
  have h := List.Pairwise.rel_getElem_of_lt (by rw [hl]; exact i.isLt)
    (by rw [hl]; exact j.isLt) hpair (show i.val<j.val from hij)
  exact of_decide_eq_true h

end FCWOW40FiniteDepthOrder
