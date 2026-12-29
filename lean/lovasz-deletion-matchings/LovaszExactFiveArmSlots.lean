import LovaszExactFiveSection
namespace LovaszMin.ExactFiveGrowth
open Classical
noncomputable section

def addArm (C:Config) (i:Fin 4) : Config := {C with arm := fun j => if j=i then true else C.arm j}

theorem arm_active (C:Config) (i:Fin 4) (s:Slot) :
    Active (addArm C i) s ↔ Active C s ∨ s=middle i ∨ s=tip i := by
  rcases s with j|⟨j,k⟩
  · simp [Active,addArm,middle,tip]
  · fin_cases k <;> by_cases h:j=i <;> simp [Active,addArm,middle,tip,h]

theorem old_not_mid (C:Config) (i:Fin 4) (h:C.arm i=false) : ¬ Active C (middle i) := by
  simp [Active,middle,h]
theorem old_not_tip (C:Config) (i:Fin 4) (h:C.arm i=false) : ¬ Active C (tip i) := by
  simp [Active,tip,h]

theorem arm_old_edges (C:Config) (i:Fin 4) (h:C.arm i=false)
    (s t:Slot) (hs:Active C s) (ht:Active C t) :
    ModelEdge (addArm C i) s t ↔ ModelEdge C s t := by
  rcases s with j|⟨j,k⟩ <;> rcases t with l|⟨l,m⟩
  · rfl
  · rfl
  · rfl
  · by_cases hj:j=i <;> by_cases hl:l=i
    · subst j;subst l
      have hk : k=0 := by simpa [Active,h] using hs
      have hm : m=0 := by simpa [Active,h] using ht
      subst k;subst m
      simp [ModelEdge,directed,addArm]
    · subst j
      simp [ModelEdge,directed,addArm,hl,Ne.symm hl]
    · subst l
      simp [ModelEdge,directed,addArm,hj,Ne.symm hj]
    · simp [ModelEdge,directed,addArm,hj,hl]

theorem arm_mid_old (C:Config) (i:Fin 4) (h:C.arm i=false) (s:Slot) (hs:Active C s) :
    ModelEdge (addArm C i) (middle i) s ↔ s=outer i := by
  rcases s with j|⟨j,k⟩
  · simp [ModelEdge,directed,middle,outer,centerRole]
  · by_cases hj:j=i
    · subst j
      have hk:k=0 := by simpa [Active,h] using hs
      subst k
      simp [ModelEdge,directed,addArm,middle,outer]
    · simp [ModelEdge,directed,addArm,middle,outer,hj,Ne.symm hj]

theorem arm_tip_old (C:Config) (i:Fin 4) (h:C.arm i=false) (s:Slot) (hs:Active C s) :
    ¬ ModelEdge (addArm C i) (tip i) s := by
  rcases s with j|⟨j,k⟩
  · simp [ModelEdge,directed,tip,centerRole]
  · by_cases hj:j=i
    · subst j
      have hk:k=0 := by simpa [Active,h] using hs
      subst k
      simp [ModelEdge,directed,addArm,tip]
    · simp [ModelEdge,directed,addArm,tip,hj,Ne.symm hj]

theorem arm_new_edges (C:Config) (i:Fin 4) :
    ModelEdge (addArm C i) (middle i) (tip i) ∧
    ¬ ModelEdge (addArm C i) (middle i) (middle i) ∧
    ¬ ModelEdge (addArm C i) (tip i) (tip i) := by
  simp [ModelEdge,directed,addArm,middle,tip]

theorem arm_old_degree (C:Config) (i:Fin 4) (h:C.arm i=false) (s:Slot) (hs:Active C s) :
    modelDegree (addArm C i) s = if s=outer i then 3 else modelDegree C s := by
  rcases s with j|⟨j,k⟩
  · rfl
  · by_cases hj:j=i
    · subst j
      have hk:k=0 := by simpa [Active,h] using hs
      subst k
      simp [modelDegree,addArm,outer]
    · simp [modelDegree,addArm,outer,hj]

theorem arm_root_same (C:Config) {i j:Fin 4} (h:j≠i) :
    rootRole (addArm C i) j=rootRole C j := by simp [rootRole,addArm,h]

theorem root_degree_two_role (C:Config) (i:Fin 4)
    (h:modelDegree C (rootRole C i)=2) : C.arm i=false := by
  cases he:C.arm i
  · rfl
  · simp [rootRole,he,modelDegree,tip] at h

theorem degree_four_role (C:Config) (s:Slot) (hs:Active C s) (h:modelDegree C s=4) :
    C.split=false ∧ s=center 0 := by
  rcases s with j|⟨i,j⟩
  · cases H:C.split
    · have e:j=0 := by simpa [Active,H] using hs
      simp [H,e,center]
    · simp [modelDegree,H] at h
      split at h <;> contradiction
  · fin_cases j <;> cases H:C.arm i <;> simp [modelDegree,H] at h

#print axioms arm_active
#print axioms arm_old_edges
#print axioms arm_mid_old
#print axioms arm_tip_old
#print axioms arm_old_degree
#print axioms root_degree_two_role
#print axioms degree_four_role
end
end LovaszMin.ExactFiveGrowth
