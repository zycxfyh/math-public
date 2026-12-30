/- UNCOMPILED finite labeled row-table assembly from prior actual local lemmas. -/
import PC3531CyclicPrefix
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod

namespace PC3531
open scoped BigOperators

def stepInt (b : Bool) : ℤ := if b then 1 else -1

theorem stepInt_unit (b : Bool) : stepInt b=1 ∨ stepInt b= -1 := by cases b <;> decide

theorem stepInt_cast_injective : Function.Injective (fun b : Bool => (stepInt b:Color)) := by
  have h : ∀ a b : Bool, (stepInt a:Color)=(stepInt b:Color) → a=b := by decide
  exact h

abbrev RowData (L M : ℕ) := (Fin M → Fin L) × (Fin M → Bool)
abbrev RowTable (L M : ℕ) := Fin M → Fin (L+1) → Color

def rowDataOK {L M : ℕ} (v : ℤ) (s : RowData L M) : Prop :=
  (∑ y : Fin M, stepInt (s.2 y))=v ∧
    ∀ y, (s.1 y < s.1 (nextRow y) → (stepInt (s.2 y):Color)= -1) ∧
      (s.1 (nextRow y)<s.1 y → (stepInt (s.2 y):Color)=1)

def cell {L M : ℕ} (c : RowTable L M) (y : Fin M) (j : ℕ) : Color :=
  if h : j≤L then c y ⟨j,by omega⟩ else 0

-- The actual finite table carries no chosen lifts: the witnesses are existential.
-- Endpoint L duplicates 0. Base vertical signed steps represent the specified v.
def liftedTable {L M : ℕ} (v : ℤ) (c : RowTable L M) : Prop :=
  ∃ (δ : Fin M → Fin L → ℤ) (d : Fin M → Bool),
    (∀ y j, δ y j=1 ∨ δ y j= -1) ∧
    (∀ y, (∑ j : Fin L, δ y j)=(L:ℤ)-2) ∧
    (∀ y j, cell c y (j.val+1)=cell c y j.val+(δ y j:Color)) ∧
    (∀ y, cell c y L=cell c y 0) ∧
    (∀ y, cell c (nextRow y) 0=cell c y 0+(stepInt (d y):Color)) ∧
    (∀ y (j : Fin L), cell c y j.val≠cell c (nextRow y) j.val) ∧
    (∑ y : Fin M, stepInt (d y))=v

def makeTable {L M : ℕ} (s : RowData L M) (c0 : Color) : RowTable L M :=
  fun y j => defectRow (s.1 y).val j.val (baseColors (fun y => stepInt (s.2 y)) c0 y)

theorem makeTable_cell {L M : ℕ} (s : RowData L M) (c0 : Color)
    (y : Fin M) (j : ℕ) (hj : j≤L) :
    cell (makeTable s c0) y j =
      defectRow (s.1 y).val j (baseColors (fun y => stepInt (s.2 y)) c0 y) := by
  simp [cell,hj,makeTable]

theorem unique_defect_sum {L : ℕ} (a : Fin L) :
    (∑ j : Fin L, (if j=a then (-1:ℤ) else 1))=(L:ℤ)-2 := by
  have h := sum_unit_steps_defects Finset.univ
    (fun j : Fin L => if j=a then (-1:ℤ) else 1)
    (by intro i _; by_cases hi : i=a <;> simp [hi])
  have he : (Finset.univ : Finset (Fin L)).filter
      (fun j => (if j=a then (-1:ℤ) else 1)= -1) = {a} := by
    ext j
    by_cases hj : j=a <;> simp [hj]
  rw [he] at h
  simpa using h

theorem makeTable_valid {L M : ℕ} {v : ℤ} (hL : (L:Color)=2) (hv : (v:Color)=0)
    (s : RowData L M) (hs : rowDataOK v s) (c0 : Color) :
    liftedTable v (makeTable s c0) := by
  let d : Fin M → ℤ := fun y => stepInt (s.2 y)
  let g : Fin M → Color := baseColors d c0
  have hd : (((∑ y : Fin M, d y):ℤ):Color)=0 := by
    change (((∑ y : Fin M, stepInt (s.2 y)):ℤ):Color)=0
    rw [hs.1,hv]
  have hg (y : Fin M) : g (nextRow y)=g y+(d y:Color) := base_next d c0 hd y
  have hbase (y : Fin M) : cell (makeTable s c0) y 0=g y := by
    rw [makeTable_cell s c0 y 0 (by omega)]
    simp [defectRow,defectTerm,g,d]
  refine ⟨fun y j => if j=s.1 y then -1 else 1, s.2, ?_, ?_, ?_, ?_, ?_, ?_, hs.1⟩
  · intro y j; by_cases h : j=s.1 y <;> simp [h]
  · intro y; exact unique_defect_sum (s.1 y)
  · intro y j
    rw [makeTable_cell s c0 y (j.val+1) (by omega),
        makeTable_cell s c0 y j.val (by omega), defectRow_step]
    by_cases h : j=s.1 y
    · simp [h]
    · have h' : j.val≠(s.1 y).val := fun he => h (Fin.ext he)
      simp [h,h']
  · intro y
    rw [hbase, makeTable_cell s c0 y L (by omega)]
    exact (defectRow_wrap_iff (s.1 y).isLt (g y)).mpr hL
  · intro y
    simp only [hbase]
    exact hg y
  · intro y
    have hdiff : g (nextRow y)-g y=(d y:Color) := by rw [hg y]; ring
    have hunit : (d y:Color)=1 ∨ (d y:Color)= -1 := by
      change (stepInt (s.2 y):Color)=1 ∨ (stepInt (s.2 y):Color)= -1
      cases s.2 y <;> decide
    have hp := (proper_rows_iff (s.1 y) (s.1 (nextRow y)) (g y) (g (nextRow y))
      (by rw [hdiff]; exact hunit)).mpr
      (by rw [hdiff]; exact hs.2 y)
    intro j
    rw [makeTable_cell s c0 y j.val (by omega),
        makeTable_cell s c0 (nextRow y) j.val (by omega)]
    exact hp j

-- Reverse every genuinely supplied lifted table, not a tuple storing a profile.
theorem liftedTable_has_data {L M : ℕ} {v : ℤ} (hM : 0<M)
    (c : RowTable L M) (hc : liftedTable v c) :
    ∃ s : RowData L M, rowDataOK v s ∧
      c=makeTable s (cell c (zeroRow M hM) 0) := by
  classical
  obtain ⟨δ,d,hunit,hsum,hstep,hwrap,hbase,hproper,hdtotal⟩ := hc
  have hrows (y : Fin M) := defectRow_reconstruction (δ y) (cell c y)
    (hunit y) (hstep y) (hsum y)
  let a : Fin M → Fin L := fun y => Classical.choose (hrows y)
  have hrow (y : Fin M) (j : ℕ) (hj : j≤L) :
      cell c y j=defectRow (a y).val j (cell c y 0) :=
    (Classical.choose_spec (hrows y)).2 j hj
  let s : RowData L M := (a,d)
  let g : Fin M → Color := fun y => cell c y 0
  have hdiff (y : Fin M) : g (nextRow y)-g y=(stepInt (d y):Color) := by
    change cell c (nextRow y) 0-cell c y 0=_
    rw [hbase y]; ring
  have hOK : rowDataOK v s := by
    refine ⟨hdtotal,?_⟩
    intro y
    have hsign : (stepInt (d y):Color)=1 ∨ (stepInt (d y):Color)= -1 := by
      cases d y <;> decide
    have hprop := (proper_rows_iff (a y) (a (nextRow y)) (g y) (g (nextRow y))
      (by rw [hdiff]; exact hsign)).mp (by
        intro j
        have hh := hproper y j
        rw [hrow y j.val (by omega),hrow (nextRow y) j.val (by omega)] at hh
        exact hh)
    rw [hdiff] at hprop
    exact hprop
  have hg : g=baseColors (fun y => stepInt (d y)) (g (zeroRow M hM)) :=
    base_unique hM _ _ hbase
  refine ⟨s,hOK,?_⟩
  funext y j
  have hj : j.val≤L := by omega
  have hh := hrow y j.val hj
  have hc' : cell c y j.val=c y j := by simp [cell,hj]
  rw [hc'] at hh
  change c y j=defectRow (a y).val j.val (g y) at hh
  rw [hh, hg] <;> rfl

end PC3531
