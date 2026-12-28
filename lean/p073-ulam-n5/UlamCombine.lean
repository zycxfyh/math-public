import UlamSemantics
namespace UlamFive
set_option maxRecDepth 10000
set_option maxHeartbeats 0
theorem branch_goal (R P : List Vertex) (v : Vertex)
    (iy : Goal adjacent cylinders (R ++ [v]) (P.filter (adjacent v)))
    (inn : Goal adjacent cylinders R (P.filter fun x => x != v)) :
    Goal adjacent cylinders R P := by
  intro C hc hr hp
  by_cases hvc : v ∈ C
  · apply iy C hc
    · intro a ha
      rcases List.mem_append.mp ha with ha|ha
      · exact hr a ha
      · simp at ha
        simpa [ha] using hvc
    · intro a ha
      rcases hp a ha with ha'|ha'
      · exact Or.inl (List.mem_append_left _ ha')
      · by_cases he : a = v
        · exact Or.inl (by simp [he])
        · exact Or.inr (List.mem_filter.mpr ⟨ha',hc v hvc a ha (Ne.symm he)⟩)
  · apply inn C hc hr
    intro a ha
    rcases hp a ha with ha'|ha'
    · exact Or.inl ha'
    · exact Or.inr (List.mem_filter.mpr ⟨ha',by simp [show a ≠ v from fun e => hvc (e ▸ ha)]⟩)

theorem adjacent_diag : ∀ v, adjacent v v = false := by decide
end UlamFive


