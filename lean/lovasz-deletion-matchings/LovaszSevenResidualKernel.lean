import LovaszSevenBitShape
import Mathlib.Tactic.FinCases

namespace LovaszMin.SevenResidual
open Classical FourSmallGeneral
def upper (r : Fin 64) (h : Fin 8) (rows : Fin 4→Fin 8) (u v : Fin 7) : Bool :=
  match u.val,v.val with
  | 0,1 => rrBit r 0
  | 0,2 => rrBit r 1
  | 0,3 => rrBit r 2
  | 1,2 => rrBit r 3
  | 1,3 => rrBit r 4
  | 2,3 => rrBit r 5
  | 4,5 => rowBit h 0
  | 4,6 => rowBit h 1
  | 5,6 => rowBit h 2
  | 0,4 => rowBit (rows 0) 0
  | 0,5 => rowBit (rows 0) 1
  | 0,6 => rowBit (rows 0) 2
  | 1,4 => rowBit (rows 1) 0
  | 1,5 => rowBit (rows 1) 1
  | 1,6 => rowBit (rows 1) 2
  | 2,4 => rowBit (rows 2) 0
  | 2,5 => rowBit (rows 2) 1
  | 2,6 => rowBit (rows 2) 2
  | 3,4 => rowBit (rows 3) 0
  | 3,5 => rowBit (rows 3) 1
  | 3,6 => rowBit (rows 3) 2
  | _,_ => false

def board (r : Fin 64) (h : Fin 8) (rows : Fin 4→Fin 8) : Graph 7 where
  adj u v := if u.val<v.val then upper r h rows u v else upper r h rows v u
  symm u v := by
    by_cases h : u.val<v.val
    · have hn : ¬v.val<u.val := by omega
      simp [h,hn]
    · by_cases hk : v.val<u.val
      · simp [h,hk]
      · have he : u=v := Fin.ext (by omega)
        subst v
        rfl
  loopless u := by fin_cases u <;> rfl

theorem board_complete (g : Graph 7) : ∃ r h rows, board r h rows=g := by
  classical
  let rf : Fin 6→Bool := fun i =>
    if i=0 then g.adj 0 1 else if i=1 then g.adj 0 2 else
    if i=2 then g.adj 0 3 else if i=3 then g.adj 1 2 else
    if i=4 then g.adj 1 3 else g.adj 2 3
  let hf : Fin 3→Bool := fun i=>if i=0 then g.adj 4 5 else
    if i=1 then g.adj 4 6 else g.adj 5 6
  obtain ⟨r,hr⟩ := rr_complete rf
  obtain ⟨h,hh⟩ := row_complete hf
  let cf : Fin 4→Fin 3→Bool := fun i j=>g.adj (root i) (other j)
  have hrows : ∃ rows : Fin 4→Fin 8, ∀ i j,rowBit (rows i) j=cf i j := by
    exact ⟨fun i=>Classical.choose (row_complete (cf i)),
      fun i j=>Classical.choose_spec (row_complete (cf i)) j⟩
  obtain ⟨rows,hc⟩ := hrows
  refine ⟨r,h,rows,?_⟩
  apply graph_ext
  intro u v
  fin_cases u <;> fin_cases v
  · exact (g.loopless 0).symm
  · exact hr 0
  · exact hr 1
  · exact hr 2
  · exact hc 0 0
  · exact hc 0 1
  · exact hc 0 2
  · exact (hr 0).trans (g.symm 0 1)
  · exact (g.loopless 1).symm
  · exact hr 3
  · exact hr 4
  · exact hc 1 0
  · exact hc 1 1
  · exact hc 1 2
  · exact (hr 1).trans (g.symm 0 2)
  · exact (hr 3).trans (g.symm 1 2)
  · exact (g.loopless 2).symm
  · exact hr 5
  · exact hc 2 0
  · exact hc 2 1
  · exact hc 2 2
  · exact (hr 2).trans (g.symm 0 3)
  · exact (hr 4).trans (g.symm 1 3)
  · exact (hr 5).trans (g.symm 2 3)
  · exact (g.loopless 3).symm
  · exact hc 3 0
  · exact hc 3 1
  · exact hc 3 2
  · exact (hc 0 0).trans (g.symm 0 4)
  · exact (hc 1 0).trans (g.symm 1 4)
  · exact (hc 2 0).trans (g.symm 2 4)
  · exact (hc 3 0).trans (g.symm 3 4)
  · exact (g.loopless 4).symm
  · exact hh 0
  · exact hh 1
  · exact (hc 0 1).trans (g.symm 0 5)
  · exact (hc 1 1).trans (g.symm 1 5)
  · exact (hc 2 1).trans (g.symm 2 5)
  · exact (hc 3 1).trans (g.symm 3 5)
  · exact (hh 0).trans (g.symm 4 5)
  · exact (g.loopless 5).symm
  · exact hh 2
  · exact (hc 0 2).trans (g.symm 0 6)
  · exact (hc 1 2).trans (g.symm 1 6)
  · exact (hc 2 2).trans (g.symm 2 6)
  · exact (hc 3 2).trans (g.symm 3 6)
  · exact (hh 1).trans (g.symm 4 6)
  · exact (hh 2).trans (g.symm 5 6)
  · exact (g.loopless 6).symm

theorem root_degree_indep (r : Fin 64) (h : Fin 8) (rows : Fin 4→Fin 8)
    (i : Fin 4) :
    degree (board r h rows) (root i)=degree (board r h (fun _=>rows i)) (root i) := by
  have he : (board r h rows).adj (root i)=(board r h (fun _=>rows i)).adj (root i) := by
    funext v
    fin_cases i <;> fin_cases v <;> rfl
  simp [degree,he]

def rowOptions (r : Fin 64) (h : Fin 8) (i : Fin 4) : List (Fin 8) :=
  (List.finRange 8).filter fun m=> decide (degree (board r h (fun _=>m)) (root i)=2)

theorem row_mem (r : Fin 64) (h : Fin 8) (rows : Fin 4→Fin 8)
    (hdeg : ∀ i,degree (board r h rows) (root i)=2) (i : Fin 4) :
    rows i ∈ rowOptions r h i := by
  apply List.mem_filter.mpr
  refine ⟨List.mem_finRange _, ?_⟩
  apply decide_eq_true_iff.mpr
  rw [←root_degree_indep r h rows i]
  exact hdeg i

def choose4 (a b c d : Fin 8) (i : Fin 4) : Fin 8 :=
  if i=0 then a else if i=1 then b else if i=2 then c else d
theorem choose4_eta (rows : Fin 4→Fin 8) :
    choose4 (rows 0) (rows 1) (rows 2) (rows 3)=rows := by
  funext i
  fin_cases i <;> rfl

def rowKey (rows : Fin 4→Fin 8) : Nat :=
  (rows 0).val+8*(rows 1).val+64*(rows 2).val+512*(rows 3).val

inductive Evidence where
  | missing (i : Fin 4)
  | avoid (a b : Fin 7) (mates : Array (Array Nat))

structure RowCert where
  key : Nat
  proof : Evidence

def rawMate (maps : Array (Array Nat)) (i : Fin 4) (v : Fin 7) : Fin 7 :=
  ⟨((maps[i.val]?.getD #[])[v.val]?.getD 0)%7, by omega⟩

def valid (g : Graph 7) (w : Evidence) : Bool :=
  match w with
  | .missing i => !(perfectB g (marks i))
  | .avoid a b maps => g.adj a b &&
      (List.finRange 4).all fun i=>matchingB (removeEdge g a b) (marks i) (rawMate maps i)

theorem valid_rejects_original (g : Graph 7)
    (ha : AdmissibleT g marks) (hm : MinimalT g marks)
    (w : Evidence) (h : valid g w=true) : False := by
  cases w with
  | missing i =>
    have hp := (perfectB_iff g (marks i)).mpr (ha i)
    simp [valid,hp] at h
  | avoid a b maps =>
    simp only [valid,Bool.and_eq_true] at h
    obtain ⟨i,hi⟩ := hm a b h.1
    exact hi ⟨rawMate maps i,
      (matchingB_iff _ _ _).mp ((List.all_eq_true.mp h.2) i (List.mem_finRange i))⟩

def guardHigh (g : Graph 7) : Bool :=
  (List.finRange 3).all fun j => decide (3≤degree g (other j) ∧ degree g (other j)≤4)

def checkBoard (table : Array (Array RowCert)) (r : Fin 64) (h : Fin 8)
    (rows : Fin 4→Fin 8) : Bool :=
  let g := board r h rows
  !(guardHigh g) ||
    (table[r.val*8+h.val]?.getD #[]).toList.any fun c =>
      (c.key == rowKey rows) && valid g c.proof

def checkCell (table : Array (Array RowCert)) (r : Fin 64) (h : Fin 8) : Bool :=
  (rowOptions r h 0).all fun a=>
  (rowOptions r h 1).all fun b=>
  (rowOptions r h 2).all fun c=>
  (rowOptions r h 3).all fun d=>
    checkBoard table r h (choose4 a b c d)

def checkR (table : Array (Array RowCert)) (r : Fin 64) : Bool :=
  (List.finRange 8).all (checkCell table r)

theorem no_residual_fixed (table : Array (Array RowCert))
    (hcheck : ∀ r,checkR table r=true) (g : Graph 7)
    (ha : AdmissibleT g marks) (hm : MinimalT g marks)
    (hr : ∀ i,degree g (root i)=2)
    (hh : ∀ j,3≤degree g (other j) ∧ degree g (other j)≤4) : False := by
  obtain ⟨r,h,rows,rfl⟩ := board_complete g
  have hs := (List.all_eq_true.mp (hcheck r)) h (List.mem_finRange h)
  have h0 := (List.all_eq_true.mp hs) (rows 0) (row_mem r h rows hr 0)
  have h1 := (List.all_eq_true.mp h0) (rows 1) (row_mem r h rows hr 1)
  have h2 := (List.all_eq_true.mp h1) (rows 2) (row_mem r h rows hr 2)
  have h3 := (List.all_eq_true.mp h2) (rows 3) (row_mem r h rows hr 3)
  rw [choose4_eta] at h3
  have hg : guardHigh (board r h rows)=true :=
    List.all_eq_true.mpr (fun j _=>decide_eq_true_iff.mpr (hh j))
  simp only [checkBoard,hg,Bool.not_true,Bool.false_or] at h3
  obtain ⟨c,_,hc⟩ := List.any_eq_true.mp h3
  have hv := (Bool.and_eq_true_iff.mp hc).2
  exact valid_rejects_original _ ha hm c.proof hv

#print axioms no_residual_fixed
#print axioms valid_rejects_original
end LovaszMin.SevenResidual

