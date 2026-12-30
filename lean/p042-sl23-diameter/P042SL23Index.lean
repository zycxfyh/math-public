import P042SL23Core
namespace SL23Research
def mulIdx : Fin 24 → Fin 24 → Fin 24 := ![
  ![15,18,21,6,9,12,0,11,20,2,14,17,1,8,23,3,13,22,5,10,16,4,7,19],
  ![17,20,23,7,10,13,1,9,19,0,12,16,2,6,22,5,14,21,4,11,15,3,8,18],
  ![16,19,22,8,11,14,2,10,18,1,13,15,0,7,21,4,12,23,3,9,17,5,6,20],
  ![6,12,9,15,21,18,3,22,13,4,19,7,5,16,10,0,20,11,1,23,8,2,17,14],
  ![8,14,11,16,22,19,4,23,12,5,20,6,3,17,9,2,18,10,0,21,7,1,15,13],
  ![7,13,10,17,23,20,5,21,14,3,18,8,4,15,11,1,19,9,2,22,6,0,16,12],
  ![0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23],
  ![1,2,0,5,3,4,7,8,6,10,11,9,13,14,12,17,15,16,20,18,19,23,21,22],
  ![2,0,1,4,5,3,8,6,7,11,9,10,14,12,13,16,17,15,19,20,18,22,23,21],
  ![20,23,17,13,7,10,9,19,1,12,16,0,6,22,2,21,5,14,15,4,11,18,3,8],
  ![19,22,16,14,8,11,10,18,2,13,15,1,7,21,0,23,4,12,17,3,9,20,5,6],
  ![18,21,15,12,6,9,11,20,0,14,17,2,8,23,1,22,3,13,16,5,10,19,4,7],
  ![11,8,14,22,19,16,12,4,23,6,5,20,9,3,17,18,10,2,21,7,0,15,13,1],
  ![9,6,12,21,18,15,13,3,22,7,4,19,10,5,16,20,11,0,23,8,1,17,14,2],
  ![10,7,13,23,20,17,14,5,21,8,3,18,11,4,15,19,9,1,22,6,2,16,12,0],
  ![3,5,4,0,2,1,15,17,16,21,23,22,18,20,19,6,8,7,12,14,13,9,11,10],
  ![4,3,5,2,1,0,16,15,17,22,21,23,19,18,20,8,7,6,14,13,12,11,10,9],
  ![5,4,3,1,0,2,17,16,15,23,22,21,20,19,18,7,6,8,13,12,14,10,9,11],
  ![22,16,19,11,14,8,18,2,10,15,1,13,21,0,7,12,23,4,9,17,3,6,20,5],
  ![23,17,20,10,13,7,19,1,9,16,0,12,22,2,6,14,21,5,11,15,4,8,18,3],
  ![21,15,18,9,12,6,20,0,11,17,2,14,23,1,8,13,22,3,10,16,5,7,19,4],
  ![13,10,7,20,17,23,21,14,5,18,8,3,15,11,4,9,1,19,6,2,22,12,0,16],
  ![12,9,6,18,15,21,22,13,3,19,7,4,16,10,5,11,0,20,8,1,23,14,2,17],
  ![14,11,8,19,16,22,23,12,4,20,6,5,17,9,3,10,2,18,7,0,21,13,1,15]]
def invIdx : Fin 24 → Fin 24 := ![3,13,22,0,11,20,6,8,7,12,23,4,9,1,19,15,17,16,21,14,5,18,2,10]
theorem idx_one : enumerated 6=(1:G) := by decide +kernel
theorem idx_inv : ∀ i : Fin 24, enumerated (invIdx i)=(enumerated i)⁻¹ := by decide +kernel
set_option maxRecDepth 65536
set_option maxHeartbeats 2000000
theorem idx_mul : ∀ i j : Fin 24, enumerated (mulIdx i j)=enumerated i*enumerated j := by decide +kernel
def pairIdx (i j : Fin 24) : Finset (Fin 24) := {i,invIdx i,j,invIdx j}
def ballIdx (S : Finset (Fin 24)) : ℕ → Finset (Fin 24)
  | 0 => {6}
  | n+1 => ballIdx S n ∪ S.biUnion (fun s => (ballIdx S n).image (mulIdx s))
theorem pairIdx_map (i j : Fin 24) :
    (pairIdx i j).image enumerated=pairSet (enumerated i) (enumerated j) := by
  simp [pairIdx,pairSet,idx_inv]
theorem ballIdx_map (S : Finset (Fin 24)) (n : ℕ) :
    (ballIdx S n).image enumerated = ball (S.image enumerated) n := by
  induction n with
  | zero => simp [ballIdx,ball,idx_one]
  | succ n ih =>
    ext v
    simp only [ballIdx,ball,Finset.mem_image,Finset.mem_union,Finset.mem_biUnion]
    rw [← ih]
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨x,hx,rfl⟩
      rcases hx with hx | ⟨s,hs,y,hy,rfl⟩
      · exact Or.inl ⟨x,hx,rfl⟩
      · exact Or.inr ⟨enumerated s,⟨s,hs,rfl⟩,enumerated y,⟨y,hy,rfl⟩,(idx_mul s y).symm⟩
    · rintro (⟨x,hx,rfl⟩ | ⟨_,⟨s,hs,rfl⟩,_,⟨y,hy,rfl⟩,rfl⟩)
      · exact ⟨x,Or.inl hx,rfl⟩
      · exact ⟨mulIdx s y,Or.inr ⟨s,hs,y,hy,rfl⟩,idx_mul s y⟩
theorem idx_full (i j : Fin 24) (h : ballIdx (pairIdx i j) 4=Finset.univ) :
    ball (pairSet (enumerated i) (enumerated j)) 4=Finset.univ := by
  rw [← pairIdx_map,← ballIdx_map,h]
  apply Finset.eq_univ_of_forall
  intro g
  obtain ⟨i,rfl⟩:=enum_surj g
  exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
def pairGoodIdx (i j : Fin 24) : Prop :=
  Q (enumerated i) ∨ enumerated i*enumerated j=enumerated j*enumerated i ∨
    ballIdx (pairIdx i j) 4=Finset.univ
instance (i j : Fin 24) : Decidable (pairGoodIdx i j) := by unfold pairGoodIdx; infer_instance
theorem pairGoodIdx_sound (i j : Fin 24) (h : pairGoodIdx i j) :
    pairGood (enumerated i) (enumerated j) := by
  rcases h with h|h|h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (idx_full i j h))
end SL23Research
