/- UNCOMPILED: exact finite labeled table bijection and cardinal consumer. -/
import PC3531CyclicTable

namespace PC3531
open scoped BigOperators

theorem makeTable_params_unique {L M : ℕ} {v : ℤ} (hM : 0<M) (hv : (v:Color)=0)
    (s t : RowData L M) (hs : rowDataOK v s) (ht : rowDataOK v t)
    (c0 c1 : Color) (he : makeTable s c0=makeTable t c1) :
    s=t ∧ c0=c1 := by
  let ds : Fin M → ℤ := fun y => stepInt (s.2 y)
  let dt : Fin M → ℤ := fun y => stepInt (t.2 y)
  let gs := baseColors ds c0
  let gt := baseColors dt c1
  have hbase (y : Fin M) : gs y=gt y := by
    have h := congrArg (fun c => cell c y 0) he
    rw [makeTable_cell s c0 y 0 (by omega),makeTable_cell t c1 y 0 (by omega)] at h
    simpa [defectRow,defectTerm,gs,gt,ds,dt] using h
  have hzero := hbase (zeroRow M hM)
  have hc : c0=c1 := by
    simpa [gs,gt,base_zero] using hzero
  have ha (y : Fin M) : s.1 y=t.1 y := by
    by_contra hne
    let j : Fin L := s.1 y
    have hne' : j.val≠(t.1 y).val := fun h => hne (Fin.ext h)
    have hEq (k : ℕ) (hk : k≤L) :
        defectRow (s.1 y).val k (gs y)=defectRow (t.1 y).val k (gt y) := by
      have h := congrArg (fun c => cell c y k) he
      rw [makeTable_cell s c0 y k hk, makeTable_cell t c1 y k hk] at h
      exact h
    have h0 := hEq j.val (by omega)
    have h1 := hEq (j.val+1) (by omega)
    rw [defectRow_step,defectRow_step] at h1
    change defectRow j.val j.val (gs y)+((if j.val=j.val then (-1:ℤ) else 1):Color) =
      defectRow (t.1 y).val j.val (gt y)+((if j.val=(t.1 y).val then (-1:ℤ) else 1):Color) at h1
    simp only [if_pos rfl,if_neg hne'] at h1
    rw [h0] at h1
    have hn : ((-1:ℤ):Color)=(1:Color) := add_left_cancel h1
    exact (by decide : ((-1:ℤ):Color)≠(1:Color)) hn
  have hsumS : (((∑ y : Fin M, ds y):ℤ):Color)=0 := by
    change (((∑ y : Fin M, stepInt (s.2 y)):ℤ):Color)=0
    rw [hs.1,hv]
  have hsumT : (((∑ y : Fin M, dt y):ℤ):Color)=0 := by
    change (((∑ y : Fin M, stepInt (t.2 y)):ℤ):Color)=0
    rw [ht.1,hv]
  have hd (y : Fin M) : s.2 y=t.2 y := by
    have hS : gs (nextRow y)=gs y+(ds y:Color) := base_next ds c0 hsumS y
    have hT : gt (nextRow y)=gt y+(dt y:Color) := base_next dt c1 hsumT y
    rw [hbase (nextRow y),hbase y,hT] at hS
    exact stepInt_cast_injective (add_left_cancel hS).symm
  exact ⟨Prod.ext (funext ha) (funext hd),hc⟩

noncomputable def cyclicTableEquiv {L M : ℕ} {v : ℤ} (hM : 0<M)
    (hL : (L:Color)=2) (hv : (v:Color)=0) :
    Color × {s : RowData L M // rowDataOK v s} ≃
      {c : RowTable L M // liftedTable v c} :=
  Equiv.ofBijective
    (fun z => ⟨makeTable z.2.val z.1,makeTable_valid hL hv z.2.val z.2.property z.1⟩)
    (by
      constructor
      · intro x y h
        have he := congrArg Subtype.val h
        obtain ⟨hs,hc⟩ := makeTable_params_unique hM hv
          x.2.val y.2.val x.2.property y.2.property x.1 y.1 he
        exact Prod.ext hc (Subtype.ext hs)
      · intro c
        obtain ⟨s,hs,he⟩ := liftedTable_has_data hM c.val c.property
        refine ⟨(cell c.val (zeroRow M hM) 0,⟨s,hs⟩),?_⟩
        exact Subtype.ext he.symm)

noncomputable def cyclicSeqCount (L M : ℕ) (v : ℤ) : ℕ := by
  classical
  exact Fintype.card {s : RowData L M // rowDataOK v s}

noncomputable def cyclicTableCount (L M : ℕ) (v : ℤ) : ℕ := by
  classical
  exact Fintype.card {c : RowTable L M // liftedTable v c}

theorem cyclic_table_count {L M : ℕ} {v : ℤ} (hM : 0<M)
    (hL : (L:Color)=2) (hv : (v:Color)=0) :
    cyclicTableCount L M v=3*cyclicSeqCount L M v := by
  classical
  unfold cyclicTableCount cyclicSeqCount
  rw [← Fintype.card_congr (cyclicTableEquiv hM hL hv),Fintype.card_prod]
  simp [Color]

end PC3531
