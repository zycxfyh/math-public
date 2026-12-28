import UlamSixData
namespace UlamSix
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def rootInfo (a : Global) : Bool :=
  (rootVertices.contains a == check4 (perm6 0) (perm6 a)) &&
  (radiusCenters.contains a == check5 (perm6 0) (perm6 a)) &&
  (rootP.contains a == (a != 0 && rootVertices.contains a))
def rootInfoGroup (q : Fin 72) : Bool := (List.finRange 10).all fun r => rootInfo (chunkIndex q r)

theorem root_info_all (h : ∀ q : Fin 72, rootInfoGroup q = true) (a : Global) : rootInfo a = true := by
  let q : Fin 72 := ⟨a.val/10,by omega⟩
  let r : Fin 10 := ⟨a.val%10,by omega⟩
  have hh := List.all_eq_true.mp (h q) r (by simp)
  have he : chunkIndex q r=a := by apply Fin.ext; dsimp [chunkIndex,q,r]; omega
  simpa [he] using hh

theorem root_membership (a : Global) (h : rootInfo a = true) :
    a ∈ rootVertices ↔ Near4 (allPerms 0) (allPerms a) := by
  simp only [rootInfo,Bool.and_eq_true] at h
  have he : rootVertices.contains a = check4 (perm6 0) (perm6 a) := by simpa using h.1.1
  rw [← check4_exact]
  change a ∈ rootVertices ↔ check4 (perm6 0) (perm6 a) = true
  rw [← he]
  simp

theorem radius_membership (a : Global) (h : rootInfo a = true) :
    a ∈ radiusCenters ↔ Near5 (allPerms 0) (allPerms a) := by
  simp only [rootInfo,Bool.and_eq_true] at h
  have he : radiusCenters.contains a = check5 (perm6 0) (perm6 a) := by simpa using h.1.2
  rw [← check5_exact]
  change a ∈ radiusCenters ↔ check5 (perm6 0) (perm6 a) = true
  rw [← he]
  simp

theorem rootP_membership (a : Global) (h : rootInfo a = true) :
    a ∈ rootP ↔ a ≠ 0 ∧ a ∈ rootVertices := by
  simp only [rootInfo,Bool.and_eq_true] at h
  have he : rootP.contains a = (a != 0 && rootVertices.contains a) := by simpa using h.2
  constructor
  · intro ha
    have htrue : rootP.contains a = true := by simpa using ha
    rw [he] at htrue
    simpa using htrue
  · intro ha
    have htrue : rootP.contains a = true := by rw [he]; simpa using ha
    simpa using htrue

abbrev RootIndex := Fin 207
def rootAt (i : RootIndex) : Global := rootVertices[i.val]?.getD 0
theorem root_length : rootVertices.length=207 := by decide
theorem root_index_coverage (a : Global) (ha : a ∈ rootVertices) :
    ∃ i : RootIndex, rootAt i = a := by
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp ha
  have h : i<207 := by simpa [root_length] using hi
  refine ⟨⟨i,h⟩,?_⟩
  simp [rootAt,List.getElem?_eq_getElem hi,he]

def adjRowOK (i : RootIndex) : Bool :=
  rootVertices.all fun b =>
    adjacent (rootAt i) b == (rootAt i != b && check4 (perm6 (rootAt i)) (perm6 b))

theorem adj_on_root (h : ∀ i : RootIndex, adjRowOK i = true)
    (a b : Global) (ha : a ∈ rootVertices) (hb : b ∈ rootVertices) :
    adjacent a b = true ↔ a ≠ b ∧ Near4 (allPerms a) (allPerms b) := by
  obtain ⟨i,rfl⟩ := root_index_coverage a ha
  have hh := List.all_eq_true.mp (h i) b hb
  have he : adjacent (rootAt i) b = (rootAt i != b && check4 (perm6 (rootAt i)) (perm6 b)) :=
    by simpa using hh
  rw [he]
  simp only [Bool.and_eq_true, bne_iff_ne]
  rw [check4_exact]
  rfl
end UlamSix


