import UlamLCS
namespace UlamFive
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def catalogue : List (List Vertex) := [[0,1,2,3,4,5,6,7,12,13,18,19,48,49,72,73,96,97],[0,1,2,3,4,6,7,8,9,12,13,14,24,48,50,60,72,74],[0,1,2,3,5,6,7,8,12,13,14,15,26,48,50,72,74,84],[0,1,2,3,6,7,8,9,10,12,14,15,24,26,36,48,72,74],[0,1,2,3,6,7,8,9,12,13,14,15,24,26,48,50,72,74],[0,1,2,3,6,8,9,12,13,14,15,16,24,26,30,48,50,72],[0,1,2,6,7,8,9,11,12,13,14,15,24,26,50,72,74,78],[0,1,2,12,14,15,24,25,26,36,38,39,72,74,75,78,80,81],[0,1,2,4,5,6,7,10,11,18,19,20,25,49,52,66,96,98],[0,1,3,4,5,6,7,10,18,19,20,21,28,49,52,96,98,108],[0,1,4,5,6,7,10,11,18,19,20,21,25,28,49,52,96,98],[0,1,4,5,7,10,11,18,19,20,21,22,25,28,31,49,52,96],[0,1,4,6,7,9,10,11,18,19,20,21,25,28,52,96,98,102],[0,1,4,5,6,7,8,10,11,18,20,21,25,28,42,49,96,98],[0,1,4,18,20,21,24,25,28,42,44,45,96,98,99,102,104,105],[0,1,6,7,8,9,10,11,14,15,20,21,24,25,74,75,98,99],[0,1,24,25,30,31,32,33,34,35,38,39,44,45,80,81,104,105],[0,2,3,6,7,8,9,12,13,14,15,17,24,26,48,50,54,74],[0,2,3,4,5,12,13,16,17,18,19,22,27,73,76,90,97,100],[0,2,3,6,8,9,24,26,27,30,32,33,48,50,51,54,56,57],[0,2,6,24,25,26,27,30,32,33,36,37,38,39,40,54,56,78],[0,2,12,24,25,26,27,30,31,32,33,34,36,38,39,54,78,80],[0,2,24,25,26,27,30,31,32,33,36,37,38,39,54,56,78,80],[0,2,24,26,27,30,31,32,33,36,37,38,39,41,48,54,56,80],[0,24,25,26,27,28,30,31,32,33,36,37,38,54,56,62,78,80],[0,2,24,25,26,30,31,32,33,35,36,37,38,39,56,72,78,80],[0,6,8,30,32,48,49,50,51,54,56,57,60,61,62,63,64,84]]
def coverSets : List (List Vertex) := cylinders ++ catalogue
def augAdj : Option Vertex → Option Vertex → Bool
  | some a, some b => adjacent a b
  | none, none => false
  | _, _ => true
def augCovers : List (List (Option Vertex)) :=
  coverSets.map fun row => none :: row.map some
theorem augDiag : ∀ v, augAdj v v = false := by
  intro v
  cases v with
  | none => rfl
  | some x => exact adjacent_diag x

theorem join_goal (R P : List (Option Vertex)) (v : Option Vertex)
    (iy : Goal augAdj augCovers (R ++ [v]) (P.filter (augAdj v)))
    (inn : Goal augAdj augCovers R (P.filter fun x => x != v)) :
    Goal augAdj augCovers R P := by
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

def augRootP : List (Option Vertex) := rootP.map some
end UlamFive

