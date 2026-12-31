import OPL163PackedData

namespace OPL163

def packedGood (s : BitVec 60) : Nat :=
  (points.filter (fun h => decide (zeroLabel h (unpack s h)))).length

def good3Fast (i j k : SpreadId) : Nat :=
  packedGood (packed i ^^^ packed j ^^^ packed k)
def good4Fast (i j k l : SpreadId) : Nat :=
  packedGood (packed i ^^^ packed j ^^^ packed k ^^^ packed l)

theorem good3Fast_eq (i j k : SpreadId) : good3Fast i j k = good3 i j k := by
  unfold good3Fast packedGood good3
  apply congrArg List.length
  apply List.filter_congr
  intro h _
  simp only [unpack_xor, unpack_packed]

theorem good4Fast_eq (i j k l : SpreadId) : good4Fast i j k l = good4 i j k l := by
  unfold good4Fast packedGood good4
  apply congrArg List.length
  apply List.filter_congr
  intro h _
  simp only [unpack_xor, unpack_packed]

def thirdFast (i j : SpreadId) : List SpreadId :=
  (laterFast j).filter (fun k => decide (k ∈ laterFast i))
def fourthFast (i j k : SpreadId) : List SpreadId :=
  (laterFast k).filter (fun l => decide (l ∈ laterFast i ∧ l ∈ laterFast j))

theorem mem_laterFast {i j : SpreadId} (hij : i < j)
    (hd : Disjoint (spread i) (spread j)) : j ∈ laterFast i := by
  rw [laterFast_eq]
  exact mem_later hij hd

theorem mem_thirdFast {i j k : SpreadId} (hij : i < j) (hjk : j < k)
    (dik : Disjoint (spread i) (spread k)) (djk : Disjoint (spread j) (spread k)) :
    k ∈ thirdFast i j := by
  simp [thirdFast,mem_laterFast hjk djk,mem_laterFast (lt_trans hij hjk) dik]

theorem mem_fourthFast {i j k l : SpreadId} (hij : i < j) (hjk : j < k) (hkl : k < l)
    (dil : Disjoint (spread i) (spread l)) (djl : Disjoint (spread j) (spread l))
    (dkl : Disjoint (spread k) (spread l)) : l ∈ fourthFast i j k := by
  simp [fourthFast,mem_laterFast hkl dkl,mem_laterFast (lt_trans hjk hkl) djl,
    mem_laterFast (lt_trans hij (lt_trans hjk hkl)) dil]

def check3Fast (i : SpreadId) : Bool :=
  (laterFast i).all (fun j => (thirdFast i j).all
    (fun k => decide (good3Fast i j k = 2 ∨ good3Fast i j k = 7)))

def check4Fast (i : SpreadId) : Bool :=
  (laterFast i).all (fun j => (thirdFast i j).all (fun k => (fourthFast i j k).all
    (fun l => decide (good4Fast i j k l = 2 ∨ good4Fast i j k l = 7))))

def RowFast (i : SpreadId) : Prop :=
  check3Fast i = true ∧ check4Fast i = true ∧
  (∀ h : Point, labelValid i h) ∧ isSpread (spread i)

theorem fastRow_triple (i j k : SpreadId) (hr : RowFast i) (hij : i < j) (hjk : j < k)
    (dij : Disjoint (spread i) (spread j)) (dik : Disjoint (spread i) (spread k))
    (djk : Disjoint (spread j) (spread k)) :
    good3 i j k = 2 ∨ good3 i j k = 7 := by
  have h := hr.1
  unfold check3Fast at h
  have h' := List.all_eq_true.mp h j (mem_laterFast hij dij)
  have h'' := of_decide_eq_true (List.all_eq_true.mp h' k (mem_thirdFast hij hjk dik djk))
  simpa only [good3Fast_eq] using h''

theorem fastRow_quad (i j k l : SpreadId) (hr : RowFast i)
    (hij : i < j) (hjk : j < k) (hkl : k < l)
    (dij : Disjoint (spread i) (spread j)) (dik : Disjoint (spread i) (spread k))
    (djk : Disjoint (spread j) (spread k)) (dil : Disjoint (spread i) (spread l))
    (djl : Disjoint (spread j) (spread l)) (dkl : Disjoint (spread k) (spread l)) :
    good4 i j k l = 2 ∨ good4 i j k l = 7 := by
  have h := hr.2.1
  unfold check4Fast at h
  have h' := List.all_eq_true.mp h j (mem_laterFast hij dij)
  have h'' := List.all_eq_true.mp h' k (mem_thirdFast hij hjk dik djk)
  have h''' := of_decide_eq_true (List.all_eq_true.mp h'' l
    (mem_fourthFast hij hjk hkl dil djl dkl))
  simpa only [good4Fast_eq] using h'''

end OPL163
