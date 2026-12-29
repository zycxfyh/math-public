import LovaszExactFiveArmLift
namespace LovaszMin.ExactFiveGrowth
open Classical
noncomputable section

def splitCenter (C:Config) (side : Fin 4→Bool) : Config := {C with split:=true,side:=side}
theorem split_active (C:Config) (side:Fin 4→Bool) (s:Slot) :
    Active (splitCenter C side) s ↔ Active C s ∨ s=center 1 ∨ s=center 2 := by
  rcases s with j|⟨j,k⟩
  · fin_cases j <;> simp [Active,splitCenter,center]
  · simp [Active,splitCenter,center]

theorem old_not_center (C:Config) (h:C.split=false) :
    ¬Active C (center 1) ∧ ¬Active C (center 2) := by simp [Active,center,h]

theorem split_noncenter_edges (C:Config) (side:Fin 4→Bool) (h:C.split=false)
    (s t:Slot) (hs:Active C s) (ht:Active C t) (h1:s≠center 0) (h2:t≠center 0) :
    ModelEdge (splitCenter C side) s t ↔ ModelEdge C s t := by
  rcases s with j|⟨i,k⟩
  · have e:j=0 := by simpa [Active,h] using hs
    exact False.elim (h1 (by simp [center,e]))
  rcases t with j|⟨l,m⟩
  · have e:j=0 := by simpa [Active,h] using ht
    exact False.elim (h2 (by simp [center,e]))
  rfl

theorem old_center_edges (C:Config) (h:C.split=false) (s:Slot) (hs:Active C s) :
    ModelEdge C (center 0) s ↔ ∃ i,s=outer i := by
  rcases s with j|⟨i,k⟩
  · simp [ModelEdge,directed,center,outer,h]
  · simp [ModelEdge,directed,center,outer,centerRole,h]

theorem split_center_edges (C:Config) (side:Fin 4→Bool) (h:C.split=false)
    (s:Slot) (hs:Active C s) :
    (ModelEdge (splitCenter C side) (center 0) s ↔ ∃ i,s=outer i ∧ side i=true) ∧
    (ModelEdge (splitCenter C side) (center 2) s ↔ ∃ i,s=outer i ∧ side i=false) ∧
    (ModelEdge (splitCenter C side) (center 1) s ↔ s=center 0) := by
  rcases s with j|⟨i,k⟩
  · have e:j=0 := by simpa [Active,h] using hs
    subst j
    simp [ModelEdge,directed,center,outer,splitCenter]
  · cases he:side i <;> simp [ModelEdge,directed,center,outer,splitCenter,centerRole,he]

theorem split_new_edges (C:Config) (side:Fin 4→Bool) :
    ModelEdge (splitCenter C side) (center 1) (center 2) ∧
    ¬ ModelEdge (splitCenter C side) (center 1) (center 1) ∧
    ¬ ModelEdge (splitCenter C side) (center 2) (center 2) := by
  simp [ModelEdge,directed,splitCenter,center]

theorem split_old_degree (C:Config) (side:Fin 4→Bool) (h:C.split=false)
    (s:Slot) (hs:Active C s) :
    modelDegree (splitCenter C side) s = if s=center 0 then 3 else modelDegree C s := by
  rcases s with j|⟨i,k⟩
  · have e:j=0 := by simpa [Active,h] using hs
    subst j
    simp [modelDegree,splitCenter,center]
  · rfl

#print axioms split_active
#print axioms split_noncenter_edges
#print axioms old_center_edges
#print axioms split_center_edges
#print axioms split_old_degree
end
end LovaszMin.ExactFiveGrowth
