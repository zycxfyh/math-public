import OPL163SpreadData

namespace OPL163

def mask (i : SpreadId) (h : Point) : Fin 16 :=
  ⟨label i h % 16, Nat.mod_lt _ (by decide)⟩

def plusMask (a b : Fin 16) : Fin 16 :=
  ⟨Nat.xor a.val b.val % 16, Nat.mod_lt _ (by decide)⟩

def zeroLabel (h : Point) (f : Fin 16) : Prop :=
  f.val = 0 ∨ f.val = h.val + 1

instance (h : Point) (f : Fin 16) : Decidable (zeroLabel h f) := by
  unfold zeroLabel
  infer_instance

-- Literal GF(2) dot product bridge and annihilator of a binary hyperplane.
theorem dot_plus (p : Point) :
    ∀ a b : Fin 16, dot (p.val+1) (plusMask a b).val =
      (dot (p.val+1) a.val + dot (p.val+1) b.val) % 2 := by
  fin_cases p <;> decide

theorem zeroLabel_iff (h : Point) :
    ∀ f : Fin 16, zeroLabel h f ↔ ∀ p ∈ plane h, dot (p.val+1) f.val = 0 := by
  fin_cases h <;> decide

theorem zero3_iff (h : Point) (a b c : Fin 16) :
    zeroLabel h (plusMask (plusMask a b) c) ↔
      ∀ p ∈ plane h,
        ((dot (p.val+1) a.val + dot (p.val+1) b.val) % 2 +
          dot (p.val+1) c.val) % 2 = 0 := by
  rw [zeroLabel_iff]
  simp only [dot_plus]

theorem zero4_iff (h : Point) (a b c d : Fin 16) :
    zeroLabel h (plusMask (plusMask (plusMask a b) c) d) ↔
      ∀ p ∈ plane h,
        (((dot (p.val+1) a.val + dot (p.val+1) b.val) % 2 +
          dot (p.val+1) c.val) % 2 + dot (p.val+1) d.val) % 2 = 0 := by
  rw [zeroLabel_iff]
  simp only [dot_plus]

def good3 (i j k : SpreadId) : Nat :=
  (points.filter (fun h => decide (zeroLabel h
    (plusMask (plusMask (mask i h) (mask j h)) (mask k h))))).length

def good4 (i j k l : SpreadId) : Nat :=
  (points.filter (fun h => decide (zeroLabel h
    (plusMask (plusMask (plusMask (mask i h) (mask j h)) (mask k h)) (mask l h))))).length

def later (i : SpreadId) : List SpreadId :=
  spreads.filter (fun j => decide (i < j ∧ Disjoint (spread i) (spread j)))

def third (i j : SpreadId) : List SpreadId :=
  (later j).filter (fun k => decide (Disjoint (spread i) (spread k)))

def fourth (i j k : SpreadId) : List SpreadId :=
  (later k).filter (fun l => decide
    (Disjoint (spread i) (spread l) ∧ Disjoint (spread j) (spread l)))

def check3 (i : SpreadId) : Bool :=
  (later i).all (fun j => (third i j).all (fun k => decide
    (good3 i j k = 2 ∨ good3 i j k = 7)))

def check4 (i : SpreadId) : Bool :=
  (later i).all (fun j => (third i j).all (fun k => (fourth i j k).all
    (fun l => decide (good4 i j k l = 2 ∨ good4 i j k l = 7))))

def RowProof (i : SpreadId) : Prop :=
  check3 i = true ∧ check4 i = true ∧
  (∀ h : Point, labelValid i h) ∧ isSpread (spread i)

theorem mem_later {i j : SpreadId} (hij : i < j)
    (hd : Disjoint (spread i) (spread j)) : j ∈ later i := by
  simp [later, spreads, hij, hd]

theorem mem_third {i j k : SpreadId} (hjk : j < k)
    (hik : Disjoint (spread i) (spread k)) (hjk' : Disjoint (spread j) (spread k)) :
    k ∈ third i j := by
  simp [third, mem_later hjk hjk', hik]

theorem mem_fourth {i j k l : SpreadId} (hkl : k < l)
    (hil : Disjoint (spread i) (spread l)) (hjl : Disjoint (spread j) (spread l))
    (hkl' : Disjoint (spread k) (spread l)) : l ∈ fourth i j k := by
  simp [fourth, mem_later hkl hkl', hil, hjl]

end OPL163
