/- UNCOMPILED finite cyclic base assignment; uses the actual local row result. -/
import PC3531RowPair

namespace PC3531
open scoped BigOperators

def nextRow {M : ℕ} (y : Fin M) : Fin M :=
  if h : y.val+1<M then ⟨y.val+1,h⟩ else ⟨0,by have := y.isLt; omega⟩

def zeroRow (M : ℕ) (hM : 0<M) : Fin M := ⟨0,hM⟩

def prefixSteps {M : ℕ} (d : Fin M → ℤ) (k : ℕ) : ℤ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin M => i.val<k), d i

theorem prefix_zero {M : ℕ} (d : Fin M → ℤ) : prefixSteps d 0=0 := by
  simp [prefixSteps]

theorem prefix_full {M : ℕ} (d : Fin M → ℤ) :
    prefixSteps d M=∑ i : Fin M, d i := by
  simp [prefixSteps, Fin.isLt]

theorem prefix_succ {M : ℕ} (d : Fin M → ℤ) (i : Fin M) :
    prefixSteps d (i.val+1)=prefixSteps d i.val+d i := by
  have hset :
      (Finset.univ : Finset (Fin M)).filter (fun j : Fin M => j.val < i.val + 1) =
        insert i (Finset.univ.filter (fun j : Fin M => j.val < i.val)) := by
    ext j
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert]
    constructor
    · intro hj
      by_cases he : j.val=i.val
      · exact Or.inl (Fin.ext he)
      · exact Or.inr (by omega)
    · rintro (rfl|hj) <;> omega
  have hn : i ∉ (Finset.univ : Finset (Fin M)).filter (fun j : Fin M => j.val < i.val) := by simp
  unfold prefixSteps
  rw [hset, Finset.sum_insert hn, add_comm]

def baseColors {M : ℕ} (d : Fin M → ℤ) (c0 : Color) (y : Fin M) : Color :=
  c0 + (prefixSteps d y.val : Color)

theorem base_zero {M : ℕ} (hM : 0<M) (d : Fin M → ℤ) (c0 : Color) :
    baseColors d c0 (zeroRow M hM)=c0 := by
  simp [baseColors,zeroRow,prefix_zero]

theorem base_next {M : ℕ} (d : Fin M → ℤ) (c0 : Color)
    (hs : (((∑ y : Fin M, d y):ℤ):Color)=0) (y : Fin M) :
    baseColors d c0 (nextRow y)=baseColors d c0 y+(d y:Color) := by
  by_cases hy : y.val+1<M
  · simp [nextRow,hy,baseColors,prefix_succ,add_assoc]
  · have he : y.val+1=M := by omega
    have hsum : (prefixSteps d y.val:Color)+(d y:Color)=0 := by
      rw [← Int.cast_add, ← prefix_succ d y,he,prefix_full,hs]
    simp [nextRow,hy,baseColors,prefix_zero,add_assoc,hsum]

theorem base_unique {M : ℕ} (hM : 0<M) (d : Fin M → ℤ) (g : Fin M → Color)
    (h : ∀ y, g (nextRow y)=g y+(d y:Color)) :
    g=baseColors d (g (zeroRow M hM)) := by
  have H : ∀ k : ℕ, ∀ hk : k<M,
      g ⟨k,hk⟩=baseColors d (g (zeroRow M hM)) ⟨k,hk⟩ := by
    intro k
    induction k with
    | zero => intro hk; simp [baseColors,zeroRow,prefix_zero]
    | succ k ih =>
      intro hk
      let y : Fin M := ⟨k,by omega⟩
      have hy : y.val+1<M := hk
      have hn : nextRow y=⟨k+1,hk⟩ := by simp [nextRow,hy,y]
      have hi := ih (by omega)
      change g y=baseColors d (g (zeroRow M hM)) y at hi
      rw [← hn,h y,hi]
      simp [baseColors,nextRow,hy,prefix_succ,add_assoc]
  funext y
  exact H y.val y.isLt

end PC3531
