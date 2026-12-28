import LovaszFiniteLogic
namespace LovaszMin
def checkRow (n i : Nat) : Bool :=
  (candidates n)[i]?.all fun a =>
    (candidates n).all fun b => (candidates n).all fun c =>
      let g := unionGraph (triple a.2 b.2 c.2)
      !(violatesB g && minimalB g (triple a.1 b.1 c.1))

theorem check_from_rows (n k : Nat) (hs : (candidates n).length = k)
    (hr : ∀ i < k, checkRow n i = true) : check n = true := by
  unfold check
  apply List.all_eq_true.mpr
  intro a ha
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp ha
  have hi' : i < k := by simpa [hs] using hi
  have h := hr i hi'
  have he' : (candidates n)[i]? = some a := List.getElem?_eq_some_iff.mpr ⟨hi,he⟩
  unfold checkRow at h
  rw [he'] at h
  exact h
#print axioms check_from_rows
end LovaszMin
