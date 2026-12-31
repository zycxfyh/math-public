/- UNCOMPILED: finite cyclic cut reindexing for double near-saturation. -/
import PC3531CyclicVertical
import Mathlib.Order.Fin.Basic

namespace PC3531

-- Rotate labeled rows so s becomes position zero; do not quotient by rotations.
def cutIndex {M : ℕ} (s i : Fin M) : Fin M :=
  if h : s.val+i.val<M then ⟨s.val+i.val,h⟩
  else ⟨s.val+i.val-M,by have := s.isLt; have := i.isLt; omega⟩

def uncutIndex {M : ℕ} (s y : Fin M) : Fin M :=
  if h : s.val≤y.val then ⟨y.val-s.val,by have := y.isLt; omega⟩
  else ⟨y.val+M-s.val,by have := s.isLt; omega⟩

theorem cut_left {M : ℕ} (s i : Fin M) : uncutIndex s (cutIndex s i)=i := by
  apply Fin.ext
  unfold uncutIndex cutIndex
  split
  · rename_i h
    simp only [Fin.val_mk] <;> split <;> simp only [Fin.val_mk] at * <;> omega
  · rename_i h
    simp only [Fin.val_mk] <;> split <;> simp only [Fin.val_mk] at * <;> omega

theorem cut_right {M : ℕ} (s y : Fin M) : cutIndex s (uncutIndex s y)=y := by
  apply Fin.ext
  unfold cutIndex uncutIndex
  split
  · rename_i h
    simp only [Fin.val_mk] <;> split <;> simp only [Fin.val_mk] at * <;> omega
  · rename_i h
    simp only [Fin.val_mk] <;> split <;> simp only [Fin.val_mk] at * <;> omega

def cutEquiv {M : ℕ} (s : Fin M) : Fin M ≃ Fin M where
  toFun := cutIndex s
  invFun := uncutIndex s
  left_inv := cut_left s
  right_inv := cut_right s

theorem cut_val_mod {M : ℕ} (s i : Fin M) :
    (cutIndex s i).val = (s.val+i.val)%M := by
  unfold cutIndex
  split
  · rename_i h
    exact (Nat.mod_eq_of_lt h).symm
  · rename_i h
    rw [Nat.mod_eq_sub_mod (by omega : M ≤ s.val+i.val)]
    exact (Nat.mod_eq_of_lt (by have := s.isLt; have := i.isLt; omega)).symm

theorem next_val_mod {M : ℕ} (i : Fin M) :
    (nextRow i).val=(i.val+1)%M := by
  unfold nextRow
  split
  · rename_i h
    exact (Nat.mod_eq_of_lt h).symm
  · rename_i h
    have he : i.val+1=M := by have := i.isLt; omega
    rw [he,Nat.mod_self]

theorem cut_next {M : ℕ} (s i : Fin M) :
    cutIndex s (nextRow i)=nextRow (cutIndex s i) := by
  apply Fin.ext
  rw [cut_val_mod,next_val_mod,next_val_mod,cut_val_mod]
  rw [Nat.add_mod_mod,Nat.mod_add_mod,Nat.add_assoc]
  
theorem cut_zero {m : ℕ} (s : Fin (m+1)) :
    cutIndex s 0=s := by
  apply Fin.ext
  simp [cutIndex,s.isLt]

theorem next_last {m : ℕ} : nextRow (Fin.last m)=(0 : Fin (m+1)) := by
  apply Fin.ext
  simp [nextRow]

theorem cut_last {m : ℕ} (s : Fin (m+1)) :
    nextRow (cutIndex s (Fin.last m))=s := by
  rw [← cut_next,next_last,cut_zero]

theorem cut_succ {m : ℕ} (s : Fin (m+1)) (i : Fin m) :
    nextRow (cutIndex s i.castSucc)=cutIndex s i.succ := by
  rw [← cut_next]
  congr 1
  apply Fin.ext
  rw [next_val_mod]
  exact Nat.mod_eq_of_lt (by simpa using Nat.succ_lt_succ i.isLt)

theorem double_near_unique_negative {L M : ℕ} (s : RowData L M)
    (hs : rowDataOK ((M:ℤ)-2) s) :
    ∃ k : Fin M, ∀ y : Fin M, s.2 y=false ↔ y=k := by
  obtain ⟨k,hk⟩ := exactly_one_negative (fun y => stepInt (s.2 y))
    (fun y => stepInt_unit (s.2 y)) hs.1
  refine ⟨k,fun y => ?_⟩
  have he : stepInt (s.2 y)= -1 ↔ s.2 y=false := by cases s.2 y <;> decide
  exact he.symm.trans (hk y)

-- Cutting after the unique negative edge gives a globally antitone word.
theorem cut_data_antitone {L m : ℕ} (s : RowData L (m+1))
    (hs : rowDataOK (((m+1:ℕ):ℤ)-2) s)
    (k : Fin (m+1)) (hk : ∀ y, s.2 y=false ↔ y=k) :
    Antitone (fun i => s.1 (cutIndex (nextRow k) i)) := by
  apply Fin.antitone_iff_succ_le.mpr
  intro i
  let y := cutIndex (nextRow k) i.castSucc
  have hy : y≠k := by
    intro he
    have hcut : cutIndex (nextRow k) (Fin.last m)=k :=
      (nextRow_bijective (m+1)).1 (cut_last (nextRow k))
    have hi : i.castSucc=Fin.last m := (cutEquiv (nextRow k)).injective (he.trans hcut.symm)
    have hh := congrArg Fin.val hi
    change i.val = m at hh
    have := i.isLt
    omega
  have hb : s.2 y=true := by
    cases h : s.2 y with
    | false => exact False.elim (hy ((hk y).mp h))
    | true => rfl
  have hle : s.1 (nextRow y)≤s.1 y := by
    by_contra hn
    have hlt : s.1 y<s.1 (nextRow y) := lt_of_not_ge hn
    have hc := (hs.2 y).1 hlt
    rw [hb] at hc
    exact (by decide : (stepInt true:Color)≠ -1) hc
  change s.1 (cutIndex (nextRow k) i.succ)≤s.1 y
  rw [← cut_succ]
  exact hle

end PC3531
