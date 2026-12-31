/- UNCOMPILED: the integer vertical signs and actual winding on every column. -/
import PC3531CyclicCount

namespace PC3531
open scoped BigOperators

theorem nextRow_bijective (M : ℕ) : Function.Bijective (@nextRow M) := by
  constructor
  · intro a b h
    have he := congrArg Fin.val h
    apply Fin.ext
    by_cases ha : a.val+1<M <;> by_cases hb : b.val+1<M <;>
      simp [nextRow,ha,hb] at he <;> omega
  · intro y
    by_cases hy : y.val=0
    · have hM : 0<M := by omega
      let x : Fin M := ⟨M-1,by omega⟩
      have hx : ¬x.val+1<M := by change ¬M-1+1<M; omega
      refine ⟨x,Fin.ext ?_⟩
      simp [nextRow,hx,hy]
    · let x : Fin M := ⟨y.val-1,by omega⟩
      have hx : x.val+1<M := by change y.val-1+1<M; omega
      refine ⟨x,Fin.ext ?_⟩
      simp [nextRow,hx,x] <;> omega

theorem sum_nextRow {M : ℕ} (f : Fin M → ℤ) :
    (∑ y : Fin M, f (nextRow y))=∑ y : Fin M, f y := by
  have hi := (nextRow_bijective M).1
  have hs := (nextRow_bijective M).2
  have himage : (Finset.univ : Finset (Fin M)).image nextRow=Finset.univ := by
    ext y
    simp only [Finset.mem_image,Finset.mem_univ,true_and,iff_true]
    exact hs y
  calc
    _ = ∑ y ∈ Finset.univ.image nextRow, f y := (Finset.sum_image hi.injOn).symm
    _ = _ := by rw [himage]

def intDefect (a j : ℕ) : ℤ := if a<j then 2 else 0

def verticalInt {L M : ℕ} (s : RowData L M) (y : Fin M) (j : Fin L) : ℤ :=
  stepInt (s.2 y)+intDefect (s.1 y).val j.val-intDefect (s.1 (nextRow y)).val j.val

theorem stepInt_neg_of_cast (b : Bool) (h : (stepInt b:Color)= -1) : stepInt b= -1 := by
  have hh : ∀ b : Bool, (stepInt b:Color)= -1 → stepInt b= -1 := by decide
  exact hh b h

theorem stepInt_pos_of_cast (b : Bool) (h : (stepInt b:Color)=1) : stepInt b=1 := by
  have hh : ∀ b : Bool, (stepInt b:Color)=1 → stepInt b=1 := by decide
  exact hh b h

theorem verticalInt_unit {L M : ℕ} {v : ℤ} (s : RowData L M)
    (hs : rowDataOK v s) (y : Fin M) (j : Fin L) :
    verticalInt s y j=1 ∨ verticalInt s y j= -1 := by
  by_cases ha : (s.1 y).val<j.val <;> by_cases hb : (s.1 (nextRow y)).val<j.val
  · simpa [verticalInt,intDefect,ha,hb] using stepInt_unit (s.2 y)
  · have hn := stepInt_neg_of_cast (s.2 y) ((hs.2 y).1 (by change (s.1 y).val<(s.1 (nextRow y)).val; omega))
    simp [verticalInt,intDefect,ha,hb,hn]
  · have hp := stepInt_pos_of_cast (s.2 y) ((hs.2 y).2 (by change (s.1 (nextRow y)).val<(s.1 y).val; omega))
    simp [verticalInt,intDefect,ha,hb,hp]
  · simpa [verticalInt,intDefect,ha,hb] using stepInt_unit (s.2 y)

theorem verticalInt_sum {L M : ℕ} {v : ℤ} (s : RowData L M)
    (hs : rowDataOK v s) (j : Fin L) :
    (∑ y : Fin M, verticalInt s y j)=v := by
  unfold verticalInt
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,
    sum_nextRow (fun y => intDefect (s.1 y).val j.val),hs.1]
  ring

theorem verticalInt_cast {L M : ℕ} {v : ℤ} (s : RowData L M)
    (hs : rowDataOK v s) (hv : (v:Color)=0) (c0 : Color)
    (y : Fin M) (j : Fin L) :
    (verticalInt s y j:Color)=cell (makeTable s c0) (nextRow y) j.val-
      cell (makeTable s c0) y j.val := by
  let d : Fin M → ℤ := fun y => stepInt (s.2 y)
  let g := baseColors d c0
  have hd : (((∑ y : Fin M, d y):ℤ):Color)=0 := by
    change (((∑ y : Fin M, stepInt (s.2 y)):ℤ):Color)=0
    rw [hs.1,hv]
  have hg : g (nextRow y)-g y=(d y:Color) := by
    change baseColors d c0 (nextRow y)-baseColors d c0 y = _
    rw [base_next d c0 hd y]
    ring
  rw [makeTable_cell s c0 (nextRow y) j.val (by omega),
      makeTable_cell s c0 y j.val (by omega),row_diff_eq]
  change _=pairDiff (s.1 y).val (s.1 (nextRow y)).val j.val (g (nextRow y)-g y)
  rw [hg]
  by_cases ha : (s.1 y).val<j.val <;> by_cases hb : (s.1 (nextRow y)).val<j.val <;>
    simp [verticalInt,intDefect,pairDiff,defectTerm,ha,hb,d]

theorem lifted_all_column_winding {L M : ℕ} {v : ℤ} (hM : 0<M) (hv : (v:Color)=0)
    (c : RowTable L M) (hc : liftedTable v c) :
    ∃ η : Fin M → Fin L → ℤ,
      (∀ y j, η y j=1 ∨ η y j= -1) ∧
      (∀ y j, (η y j:Color)=cell c (nextRow y) j.val-cell c y j.val) ∧
      ∀ j, (∑ y : Fin M, η y j)=v := by
  obtain ⟨s,hs,he⟩ := liftedTable_has_data hM c hc
  refine ⟨verticalInt s,verticalInt_unit s hs,?_,verticalInt_sum s hs⟩
  intro y j
  rw [he]
  exact verticalInt_cast s hs hv _ y j

end PC3531
