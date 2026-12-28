import UlamClassValid
namespace UlamFive
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def representativeIndex (k : Fin 4) : Fin 27 := (#[0,1,4,7] : Array (Fin 27))[k.val]?.getD 0
def orbitOf (j : Fin 27) : Fin 4 := (#[0,1,1,1,2,1,1,3,1,1,2,1,1,1,3,0,0,1,1,3,1,1,2,1,1,1,1] : Array (Fin 4))[j.val]?.getD 0
def relabelIndex (j : Fin 27) : Vertex := (#[0,0,2,6,0,8,12,0,1,3,1,9,13,7,1,6,48,14,4,2,50,48,24,74,24,72,60] : Array Vertex)[j.val]?.getD 0
def images : Array (List Vertex) := #[[0,1,2,3,4,5,6,7,12,13,18,19,48,49,72,73,96,97],[0,1,2,3,4,6,7,8,9,12,13,14,24,48,50,60,72,74],[2,3,0,1,5,12,13,14,15,6,7,8,26,72,74,84,48,50],[6,7,8,9,10,0,1,2,3,14,15,12,48,24,26,36,74,72],[0,1,2,3,6,7,8,9,12,13,14,15,24,26,48,50,72,74],[12,13,14,15,16,2,3,0,1,8,9,6,72,26,24,30,50,48],[8,9,6,7,11,14,15,12,13,0,1,2,50,74,72,78,24,26],[0,1,2,12,14,15,24,25,26,36,38,39,72,74,75,78,80,81],[1,0,4,5,2,7,6,10,11,18,19,20,25,49,52,66,96,98],[4,5,1,0,3,18,19,20,21,7,6,10,28,96,98,108,49,52],[1,0,4,5,7,6,10,11,18,19,20,21,25,28,49,52,96,98],[18,19,20,21,22,4,5,1,0,10,11,7,96,28,25,31,52,49],[10,11,7,6,9,20,21,18,19,1,0,4,52,98,96,102,25,28],[7,6,10,11,8,1,0,4,5,20,21,18,49,25,28,42,98,96],[1,0,4,18,20,21,25,24,28,42,44,45,96,98,99,102,104,105],[6,7,8,9,10,11,0,1,14,15,20,21,24,25,74,75,98,99],[30,31,32,33,34,35,24,25,38,39,44,45,0,1,80,81,104,105],[14,15,12,13,17,8,9,6,7,2,3,0,74,50,48,54,26,24],[3,2,5,4,0,13,12,16,17,19,18,22,27,73,76,90,97,100],[2,3,0,6,8,9,26,27,24,30,32,33,48,50,51,54,56,57],[36,37,38,39,40,26,27,24,25,32,33,30,78,2,0,6,56,54],[30,31,32,33,34,24,25,26,27,38,39,36,54,0,2,12,80,78],[24,25,26,27,30,31,32,33,36,37,38,39,0,2,54,56,78,80],[38,39,36,37,41,32,33,30,31,26,27,24,80,56,54,48,2,0],[24,25,26,27,28,30,31,32,33,36,37,38,0,54,56,62,78,80],[32,33,30,31,35,38,39,36,37,24,25,26,56,80,78,72,0,2],[60,61,62,63,64,50,51,48,49,56,57,54,84,8,6,0,32,30]]
def rowImage (j : Fin 27) : List Vertex := images[j.val]?.getD []
def rowAt (j : Fin 27) (i : Fin 18) : Vertex := (row j)[i.val]?.getD 0
def imageAt (j : Fin 27) (i : Fin 18) : Vertex := (rowImage j)[i.val]?.getD 0
def repAt (j : Fin 27) (i : Fin 18) : Vertex := rowAt (representativeIndex (orbitOf j)) i

theorem image_eq : ∀ j : Fin 27, (rowImage j).toFinset = (row j).toFinset := by decide
theorem row_coverage : ∀ (j : Fin 27) (v : Vertex), v ∈ row j ↔ ∃ i : Fin 18, rowAt j i = v := by decide
theorem image_coverage : ∀ (j : Fin 27) (v : Vertex), v ∈ rowImage j ↔ ∃ i : Fin 18, imageAt j i = v := by decide
theorem mapped_positions : ∀ (j : Fin 27) (i : Fin 18) (x : Fin 5),
    pos (imageAt j i) (pos (relabelIndex j) x) = pos (repAt j i) x := by decide

theorem mapped_perm (j : Fin 27) (i : Fin 18) :
    Relabel (allPerms (relabelIndex j)) (allPerms (repAt j i)) = allPerms (imageAt j i) := by
  apply Equiv.ext
  intro x
  let r := allPerms (relabelIndex j)
  change pos (repAt j i) (r.symm x) = pos (imageAt j i) x
  have h := mapped_positions j i (r.symm x)
  change pos (imageAt j i) (r (r.symm x)) = pos (repAt j i) (r.symm x) at h
  rw [Equiv.apply_symm_apply] at h
  exact h.symm

noncomputable def representative (k : Fin 4) : Finset (Equiv.Perm (Fin 5)) :=
  nativeRow (representativeIndex k)

theorem row_orbit (j : Fin 27) :
    (representative (orbitOf j)).map (Relabel (allPerms (relabelIndex j))).toEmbedding = nativeRow j := by
  apply Finset.ext
  intro p
  constructor
  · intro hp
    obtain ⟨q,hq,hp⟩ := Finset.mem_map.mp hp
    obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hq
    obtain ⟨i,hi⟩ := (row_coverage (representativeIndex (orbitOf j)) a).mp (List.mem_toFinset.mp ha)
    have he : repAt j i = a := hi
    have hi' : imageAt j i ∈ (rowImage j).toFinset :=
      List.mem_toFinset.mpr ((image_coverage j _).mpr ⟨i,rfl⟩)
    rw [image_eq] at hi'
    refine Finset.mem_map.mpr ⟨imageAt j i,hi',?_⟩
    change allPerms (imageAt j i) = p
    change Relabel (allPerms (relabelIndex j)) (allPerms a) = p at hp
    rw [← mapped_perm j i,he]
    exact hp
  · intro hp
    obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp hp
    rw [← image_eq j] at hb
    obtain ⟨i,hi⟩ := (image_coverage j b).mp (List.mem_toFinset.mp hb)
    have ha : repAt j i ∈ (row (representativeIndex (orbitOf j))).toFinset :=
      List.mem_toFinset.mpr ((row_coverage _ _).mpr ⟨i,rfl⟩)
    refine Finset.mem_map.mpr ⟨allPerms (repAt j i),Finset.mem_map.mpr ⟨_,ha,rfl⟩,?_⟩
    change Relabel (allPerms (relabelIndex j)) (allPerms (repAt j i)) = allPerms b
    rw [mapped_perm j i,hi]

def RelabelEq (F G : Finset (Equiv.Perm (Fin 5))) : Prop :=
  ∃ r : Equiv.Perm (Fin 5), F.map (Relabel r).toEmbedding = G

theorem relabel_comp (F : Finset (Equiv.Perm (Fin 5))) (r s : Equiv.Perm (Fin 5)) :
    (F.map (Relabel r).toEmbedding).map (Relabel s).toEmbedding =
      F.map (Relabel (r.trans s)).toEmbedding := by
  rw [Finset.map_map]
  congr 1

theorem relabel_symm {F G : Finset (Equiv.Perm (Fin 5))} (h : RelabelEq F G) : RelabelEq G F := by
  obtain ⟨r,hr⟩ := h
  refine ⟨r.symm,?_⟩
  rw [← hr,relabel_comp]
  have h : r.trans r.symm = Equiv.refl _ := by simp
  rw [h]
  have he : (Relabel (Equiv.refl (Fin 5))).toEmbedding = Function.Embedding.refl _ := by
    apply Function.Embedding.ext
    intro p
    apply Equiv.ext
    intro x
    rfl
  rw [he]
  exact Finset.map_refl

theorem relabel_trans {F G H : Finset (Equiv.Perm (Fin 5))}
    (h1 : RelabelEq F G) (h2 : RelabelEq G H) : RelabelEq F H := by
  obtain ⟨r,hr⟩ := h1
  obtain ⟨s,hs⟩ := h2
  exact ⟨r.trans s,by rw [← relabel_comp,hr,hs]⟩

theorem four_orbit_cover (F : Finset (Equiv.Perm (Fin 5)))
    (hcard : F.card = 18) (hF : Anticode F) (hn : ¬InCylinder F) :
    ∃ k : Fin 4, RelabelEq (representative k) F := by
  obtain ⟨p,j,hj⟩ := original_catalogue_complete F hcard hF hn
  refine ⟨orbitOf j,relabel_trans ⟨allPerms (relabelIndex j),row_orbit j⟩ ?_⟩
  exact relabel_symm ⟨p,hj⟩
end UlamFive


