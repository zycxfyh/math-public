import UlamSixValidity
namespace UlamSix
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def representativeIndex (k : Fin 4) : Fin 16 := (#[3, 0, 1, 2] : Array (Fin 16))[k.val]?.getD 0
def orbitOf (j : Fin 16) : Fin 4 := (#[1, 2, 3, 0, 2, 3, 0, 1, 1, 1, 3, 0, 2, 2, 0, 3] : Array (Fin 4))[j.val]?.getD 0
def relabelIndex (j : Fin 16) : Global := (#[0, 0, 0, 0, 1, 1, 1, 6, 48, 360, 2, 2, 24, 240, 12, 122] : Array (Global))[j.val]?.getD 0
def images : Array (List Global) := #[[0, 1, 2, 3, 4, 5, 6, 7, 12, 13, 18, 19, 48, 49, 72, 73, 96, 97, 360, 361, 480, 481, 600, 601], [0, 1, 2, 3, 6, 7, 8, 9, 12, 13, 14, 15, 24, 26, 48, 50, 72, 74, 240, 242, 360, 362, 480, 482], [0, 1, 2, 12, 14, 15, 24, 25, 26, 36, 38, 39, 72, 74, 75, 78, 80, 81, 122, 132, 242, 252, 480, 486], [0, 1, 2, 12, 72, 78, 80, 81, 120, 121, 122, 132, 192, 198, 200, 201, 480, 486, 488, 489, 504, 510, 512, 513], [1, 0, 4, 5, 7, 6, 10, 11, 18, 19, 20, 21, 25, 28, 49, 52, 96, 98, 241, 244, 361, 364, 600, 602], [1, 0, 4, 18, 20, 21, 25, 24, 28, 42, 44, 45, 96, 98, 99, 102, 104, 105, 124, 138, 244, 258, 600, 606], [1, 0, 4, 18, 96, 102, 104, 105, 121, 120, 124, 138, 216, 222, 224, 225, 600, 606, 608, 609, 624, 630, 632, 633], [6, 7, 8, 9, 10, 11, 0, 1, 14, 15, 20, 21, 24, 25, 74, 75, 98, 99, 240, 241, 482, 483, 602, 603], [30, 31, 32, 33, 34, 35, 24, 25, 38, 39, 44, 45, 0, 1, 80, 81, 104, 105, 120, 121, 488, 489, 608, 609], [150, 151, 152, 153, 154, 155, 144, 145, 158, 159, 164, 165, 120, 121, 200, 201, 224, 225, 0, 1, 512, 513, 632, 633], [2, 3, 0, 6, 8, 9, 26, 27, 24, 30, 32, 33, 48, 50, 51, 54, 56, 57, 120, 126, 240, 246, 360, 366], [2, 3, 0, 6, 48, 54, 56, 57, 122, 123, 120, 126, 168, 174, 176, 177, 360, 366, 368, 369, 384, 390, 392, 393], [24, 25, 26, 27, 30, 31, 32, 33, 36, 37, 38, 39, 0, 2, 54, 56, 78, 80, 120, 122, 366, 368, 486, 488], [144, 145, 146, 147, 150, 151, 152, 153, 156, 157, 158, 159, 120, 122, 174, 176, 198, 200, 0, 2, 390, 392, 510, 512], [8, 9, 6, 0, 24, 30, 32, 33, 128, 129, 126, 120, 144, 150, 152, 153, 240, 246, 248, 249, 264, 270, 272, 273], [122, 123, 120, 126, 128, 129, 146, 147, 144, 150, 152, 153, 168, 170, 171, 174, 176, 177, 0, 6, 264, 270, 384, 390]]
def rowImage (j : Fin 16) : List Global := images[j.val]?.getD []
def rowAt (j : Fin 16) (i : Fin 24) : Global := (catAt j)[i.val]?.getD 0
def imageAt (j : Fin 16) (i : Fin 24) : Global := (rowImage j)[i.val]?.getD 0
def repAt (j : Fin 16) (i : Fin 24) : Global := rowAt (representativeIndex (orbitOf j)) i

theorem image_eq : ∀ j : Fin 16, (rowImage j).toFinset = (catAt j).toFinset := by decide
theorem row_len : ∀ j : Fin 16, (catAt j).length = 24 := by decide
theorem image_len : ∀ j : Fin 16, (rowImage j).length = 24 := by decide
theorem indexed_coverage (l : List Global) (hl : l.length = 24) (v : Global) :
    v ∈ l ↔ ∃ i : Fin 24, (l[i.val]?).getD 0 = v := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨i,hi,he⟩
    exact ⟨⟨i,by omega⟩,by simp [List.getElem?_eq_getElem hi,he]⟩
  · rintro ⟨i,hi⟩
    have hh := i.isLt
    have h : i.val < l.length := by omega
    exact ⟨i.val,h,by simpa [List.getElem?_eq_getElem h] using hi⟩
theorem row_coverage (j : Fin 16) (v : Global) : v ∈ catAt j ↔ ∃ i : Fin 24, rowAt j i = v :=
  indexed_coverage (catAt j) (row_len j) v
theorem image_coverage (j : Fin 16) (v : Global) : v ∈ rowImage j ↔ ∃ i : Fin 24, imageAt j i = v :=
  indexed_coverage (rowImage j) (image_len j) v
theorem mapped_positions_0 : ∀ (i : Fin 24) (x : Fin 6), pos6 (imageAt 0 i) (pos6 (relabelIndex 0) x) = pos6 (repAt 0 i) x := by decide
theorem mapped_positions_1 : ∀ (i : Fin 24) (x : Fin 6), pos6 (imageAt 1 i) (pos6 (relabelIndex 1) x) = pos6 (repAt 1 i) x := by decide
theorem mapped_positions_2 : ∀ (i : Fin 24) (x : Fin 6), pos6 (imageAt 2 i) (pos6 (relabelIndex 2) x) = pos6 (repAt 2 i) x := by decide
theorem mapped_positions_3 : ∀ (i : Fin 24) (x : Fin 6), pos6 (imageAt 3 i) (pos6 (relabelIndex 3) x) = pos6 (repAt 3 i) x := by decide
theorem mapped_positions_4 : ∀ (i : Fin 24) (x : Fin 6), pos6 (imageAt 4 i) (pos6 (relabelIndex 4) x) = pos6 (repAt 4 i) x := by decide
theorem mapped_positions_5 : ∀ (i : Fin 24) (x : Fin 6), pos6 (imageAt 5 i) (pos6 (relabelIndex 5) x) = pos6 (repAt 5 i) x := by decide
theorem mapped_positions_6 : ∀ (i : Fin 24) (x : Fin 6), pos6 (imageAt 6 i) (pos6 (relabelIndex 6) x) = pos6 (repAt 6 i) x := by decide
theorem mapped_positions_7 : ∀ (i : Fin 24) (x : Fin 6), pos6 (imageAt 7 i) (pos6 (relabelIndex 7) x) = pos6 (repAt 7 i) x := by decide
theorem mapped_positions_8 : ∀ (i : Fin 24) (x : Fin 6), pos6 (imageAt 8 i) (pos6 (relabelIndex 8) x) = pos6 (repAt 8 i) x := by decide
theorem mapped_positions_9 : ∀ (i : Fin 24) (x : Fin 6), pos6 (imageAt 9 i) (pos6 (relabelIndex 9) x) = pos6 (repAt 9 i) x := by decide
theorem mapped_positions_10 : ∀ (i : Fin 24) (x : Fin 6), pos6 (imageAt 10 i) (pos6 (relabelIndex 10) x) = pos6 (repAt 10 i) x := by decide
theorem mapped_positions_11 : ∀ (i : Fin 24) (x : Fin 6), pos6 (imageAt 11 i) (pos6 (relabelIndex 11) x) = pos6 (repAt 11 i) x := by decide
theorem mapped_positions_12 : ∀ (i : Fin 24) (x : Fin 6), pos6 (imageAt 12 i) (pos6 (relabelIndex 12) x) = pos6 (repAt 12 i) x := by decide
theorem mapped_positions_13 : ∀ (i : Fin 24) (x : Fin 6), pos6 (imageAt 13 i) (pos6 (relabelIndex 13) x) = pos6 (repAt 13 i) x := by decide
theorem mapped_positions_14 : ∀ (i : Fin 24) (x : Fin 6), pos6 (imageAt 14 i) (pos6 (relabelIndex 14) x) = pos6 (repAt 14 i) x := by decide
theorem mapped_positions_15 : ∀ (i : Fin 24) (x : Fin 6), pos6 (imageAt 15 i) (pos6 (relabelIndex 15) x) = pos6 (repAt 15 i) x := by decide
theorem mapped_positions : ∀ (j : Fin 16) (i : Fin 24) (x : Fin 6),
    pos6 (imageAt j i) (pos6 (relabelIndex j) x) = pos6 (repAt j i) x

 := by
  intro j
  fin_cases j
  · exact mapped_positions_0
  · exact mapped_positions_1
  · exact mapped_positions_2
  · exact mapped_positions_3
  · exact mapped_positions_4
  · exact mapped_positions_5
  · exact mapped_positions_6
  · exact mapped_positions_7
  · exact mapped_positions_8
  · exact mapped_positions_9
  · exact mapped_positions_10
  · exact mapped_positions_11
  · exact mapped_positions_12
  · exact mapped_positions_13
  · exact mapped_positions_14
  · exact mapped_positions_15
theorem mapped_perm (j : Fin 16) (i : Fin 24) :
    Relabel (allPerms (relabelIndex j)) (allPerms (repAt j i)) = allPerms (imageAt j i) := by
  apply Equiv.ext
  intro x
  let r := allPerms (relabelIndex j)
  change pos6 (repAt j i) (r.symm x) = pos6 (imageAt j i) x
  have h := mapped_positions j i (r.symm x)
  change pos6 (imageAt j i) (r (r.symm x)) = pos6 (repAt j i) (r.symm x) at h
  rw [Equiv.apply_symm_apply] at h
  exact h.symm

noncomputable def representative (k : Fin 4) : Finset (Equiv.Perm (Fin 6)) :=
  nativeRow (representativeIndex k)

theorem row_orbit (j : Fin 16) :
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
    have ha : repAt j i ∈ (catAt (representativeIndex (orbitOf j))).toFinset :=
      List.mem_toFinset.mpr ((row_coverage _ _).mpr ⟨i,rfl⟩)
    refine Finset.mem_map.mpr ⟨allPerms (repAt j i),Finset.mem_map.mpr ⟨_,ha,rfl⟩,?_⟩
    change Relabel (allPerms (relabelIndex j)) (allPerms (repAt j i)) = allPerms b
    rw [mapped_perm j i,hi]

def RelabelEq (F G : Finset (Equiv.Perm (Fin 6))) : Prop :=
  ∃ r : Equiv.Perm (Fin 6), F.map (Relabel r).toEmbedding = G

theorem relabel_comp (F : Finset (Equiv.Perm (Fin 6))) (r s : Equiv.Perm (Fin 6)) :
    (F.map (Relabel r).toEmbedding).map (Relabel s).toEmbedding =
      F.map (Relabel (r.trans s)).toEmbedding := by
  rw [Finset.map_map]
  congr 1

theorem relabel_symm {F G : Finset (Equiv.Perm (Fin 6))} (h : RelabelEq F G) : RelabelEq G F := by
  obtain ⟨r,hr⟩ := h
  refine ⟨r.symm,?_⟩
  rw [← hr,relabel_comp]
  have h : r.trans r.symm = Equiv.refl _ := by simp
  rw [h]
  have he : (Relabel (Equiv.refl (Fin 6))).toEmbedding = Function.Embedding.refl _ := by
    apply Function.Embedding.ext
    intro p
    apply Equiv.ext
    intro x
    rfl
  rw [he]
  exact Finset.map_refl

theorem relabel_trans {F G H : Finset (Equiv.Perm (Fin 6))}
    (h1 : RelabelEq F G) (h2 : RelabelEq G H) : RelabelEq F H := by
  obtain ⟨r,hr⟩ := h1
  obtain ⟨s,hs⟩ := h2
  exact ⟨r.trans s,by rw [← relabel_comp,hr,hs]⟩

theorem four_orbit_cover (F : Finset (Equiv.Perm (Fin 6)))
    (hcard : F.card = 24) (hF : Anticode F) (hn : ¬ InCylinder F) (hb : ¬ InRadiusOne F) :
    ∃ k : Fin 4, RelabelEq (representative k) F := by
  obtain ⟨p,j,hj⟩ := original_catalogue_complete F (le_of_eq hcard.symm) hF hn hb
  refine ⟨orbitOf j,relabel_trans ⟨allPerms (relabelIndex j),row_orbit j⟩ ?_⟩
  exact relabel_symm ⟨p,hj⟩
end UlamSix


